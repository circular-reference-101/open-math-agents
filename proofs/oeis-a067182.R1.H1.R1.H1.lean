import OMAReductions.R_oeis_a067182_R1_H1_R1

-- Step oeis-a067182.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a067182.R1.H1.R1
-- Credit: @circular-reference-101

open OMA.S_oeis_a067182 in
theorem OMA.solution : OMA.R_oeis_a067182_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a067182_R1_H1_R1.H1 digitSum
  decide +kernel
