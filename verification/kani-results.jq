# A successful harness can still have an unsatisfied cover. Recount the
# individual checks, keeping unreachable assertions separate from passes.
def checked_counts($harness):
  reduce .[] as $check (
    {total_properties: 0, passed: 0, unreachable: 0, satisfied: 0,
     failed: 0, undetermined: 0, solver_error: 0, unsatisfiable: 0, covered: 0, uncovered: 0};
    .total_properties += 1
    | if $check.category == "cover" then
        if $check.status == "Satisfied" then .satisfied += 1
        else error("cover not satisfied in \($harness): \($check.description)") end
      elif $check.status == "Success" then .passed += 1
      elif $check.status == "Unreachable" then .unreachable += 1
      else error("unexpected check in \($harness): \($check.status) \($check.description)") end
  );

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
| all($results[];
    .harness_id as $harness
    | $details_by_id[$harness].property_details as $counts
    | if .status != "Success" then error("failed Kani harness: \($harness)")
      elif (.checks | type) != "array" or (.checks | length) == 0
      then error("incomplete Kani checks in \($harness)")
      elif (.checks | checked_counts($harness)) != $counts
      then error("inconsistent Kani property counts in \($harness)")
      else true end)
