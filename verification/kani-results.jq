# Kani 0.68 records the selected harnesses before running them.
if length != 1 then error("expected one Kani report") else .[0] end
| .verification_results as {$summary, $results}
| .harness_metadata as $metadata
| .property_details as $details
| if any($metadata, $results, $details; type != "array")
  then error("invalid Kani report arrays") else . end
| ($metadata | map(.pretty_name) | sort) as $harnesses
| ($harnesses | length) as $count
| if $count == 0 or any($harnesses[]; type != "string" or length == 0)
    or $harnesses != ($harnesses | unique)
    or $harnesses != ($results | map(.harness_id) | sort)
    or $harnesses != ($details | map(.harness_id) | sort)
    or ($summary | [.status, .total_harnesses, .executed, .successful, .failed])
      != ["completed", $count, $count, $count, 0]
  then error("incomplete or unsuccessful Kani harness results") else . end
| INDEX($details[]; .harness_id) as $details_by_id
# A successful harness can still have an unsatisfied cover. Cross-check the
# checks array with the counts Kani reports for the same property results.
| all($results[];
    .harness_id as $harness
    | $details_by_id[$harness].property_details as $counts
    | if .status != "Success" then error("failed Kani harness: \($harness)")
      elif (.checks | type) != "array" or (.checks | length) != $counts.total_properties
      then error("incomplete Kani checks in \($harness)")
      else [.checks[] | select(.category == "cover")] as $covers
      | all($covers[];
          if .status == "Satisfied" then true
          else error("cover not satisfied in \($harness): \(.description)") end)
        and (if ($covers | length) == $counts.satisfied then true
             else error("incomplete Kani covers in \($harness)") end)
      end)
