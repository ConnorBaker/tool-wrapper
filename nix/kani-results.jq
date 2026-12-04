# Require each inventoried harness, even those with assertions alone.
(reduce .[].verification_results.results[] as $run ({};
  $run.harness_id as $id |
  if has($id) then error("duplicate harness "+$id)
  elif $run.status != "Success" then error("failed harness "+$id)
  else .[$id] = [$run.checks[] | select(.category == "cover") |
    if .status == "Satisfied" then .description else error("unreached cover in "+$id+": "+.description) end]
  end
)) as $actual |
all($expected[0] | to_entries[];
  .key as $id |
  if ($actual | has($id) | not) then error("missing harness "+$id)
  else (.value - $actual[$id]) as $missing |
    if $missing == [] then true else error("missing covers in "+$id+": "+($missing | join(", "))) end
  end
)
