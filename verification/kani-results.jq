# Kani can succeed with an unsatisfied or unreachable cover property.
if length != 1 then error("expected one Kani report") else .[0].verification_results.results end
| if type != "array" or length == 0 then error("no Kani harness results") else . end
| all(.[];
    .harness_id as $harness
    | if .status != "Success" then error("failed Kani harness: \($harness)")
      else all(.checks[] | select(.category == "cover");
        if .status == "Satisfied" then true
        else error("cover not satisfied in \($harness): \(.description)") end)
      end)
