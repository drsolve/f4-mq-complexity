import F4Proofs.Ranks.PeakWindow

namespace F4Support.SquareMQ

/- Each leaf uses the two linear bounds on every signed recurrence in
the indicated window. The split points and linear implications are all
checked over the reals by the Lean kernel. -/

section

open Lean in
local macro "window_cell" s:num j:num w:ident c:ident f:ident a:ident : tactic => do
  let mut facts : Array (TSyntax `term) := #[← `(($w).meet), ← `($f), ← `($a),
    ← `(($c).center.1), ← `(($c).center.2)]
  for i in [:s.getNat+1] do
    let v := quote i
    facts := facts ++ #[← `((($c).forward $v (by decide)).1), ← `((($c).forward $v (by decide)).2)]
  for i in [:j.getNat+3] do
    let v := quote i
    facts := facts ++ #[← `((($c).back $v (by decide)).1), ← `((($c).back $v (by decide)).2)]
  for i in [:s.getNat+3] do
    let v := quote i
    facts := facts.push (← `(($w).fpos $v))
    if i < s.getNat+2 then facts := facts.push (← `(($w).fmono $v (by decide)))
  for i in [:j.getNat+5] do
    let v := quote i
    facts := facts.push (← `(($w).bpos $v))
    if i < j.getNat+4 then facts := facts.push (← `(($w).bmono $v (by decide)))
  `(tactic| linarith only [$facts,*])

set_option maxHeartbeats 1200000

private theorem window_1_2 {F B ρ τ ε} (w : PeakWindow 1 2 F B ρ τ ε)
    (hr : 3/250 ≤ ρ) (hR : ρ ≤ 9/200) (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200)
    (first : F 1 ≤ B 2) (last : B 6 < F 3) : False := by
  rcases le_total τ (103/400) with cut2 | cut2
  · have c := w.box hr hR hl cut2
    window_cell 1 2 w c first last
  · rcases le_total ρ (57/2000) with cut4 | cut4
    · rcases le_total τ (269/800) with cut6 | cut6
      · have c := w.box hr cut4 cut2 cut6
        window_cell 1 2 w c first last
      · rcases le_total ρ (81/4000) with cut8 | cut8
        · rcases le_total τ (601/1600) with cut10 | cut10
          · have c := w.box hr cut8 cut6 cut10
            window_cell 1 2 w c first last
          · rcases le_total ρ (129/8000) with cut12 | cut12
            · rcases le_total τ (253/640) with cut14 | cut14
              · have c := w.box hr cut12 cut10 cut14
                window_cell 1 2 w c first last
              · rcases le_total ρ (9/640) with cut16 | cut16
                · rcases le_total τ (2593/6400) with cut18 | cut18
                  · have c := w.box hr cut16 cut14 cut18
                    window_cell 1 2 w c first last
                  · rcases le_total ρ (417/32000) with cut20 | cut20
                    · rcases le_total τ (5249/12800) with cut22 | cut22
                      · have c := w.box hr cut20 cut18 cut22
                        window_cell 1 2 w c first last
                      · rcases le_total ρ (801/64000) with cut24 | cut24
                        · have c := w.box hr cut24 cut22 hu
                          window_cell 1 2 w c first last
                        · have c := w.box cut24 cut20 cut22 hu
                          window_cell 1 2 w c first last
                    · rcases le_total τ (5249/12800) with cut22 | cut22
                      · have c := w.box cut20 cut16 cut18 cut22
                        window_cell 1 2 w c first last
                      · rcases le_total ρ (867/64000) with cut24 | cut24
                        · have c := w.box cut20 cut24 cut22 hu
                          window_cell 1 2 w c first last
                        · have c := w.box cut24 cut16 cut22 hu
                          window_cell 1 2 w c first last
                · rcases le_total τ (2593/6400) with cut18 | cut18
                  · have c := w.box cut16 cut12 cut14 cut18
                    window_cell 1 2 w c first last
                  · rcases le_total ρ (483/32000) with cut20 | cut20
                    · have c := w.box cut16 cut20 cut18 hu
                      window_cell 1 2 w c first last
                    · have c := w.box cut20 cut12 cut18 hu
                      window_cell 1 2 w c first last
            · rcases le_total τ (253/640) with cut14 | cut14
              · have c := w.box cut12 cut8 cut10 cut14
                window_cell 1 2 w c first last
              · rcases le_total ρ (291/16000) with cut16 | cut16
                · rcases le_total τ (2593/6400) with cut18 | cut18
                  · have c := w.box cut12 cut16 cut14 cut18
                    window_cell 1 2 w c first last
                  · rcases le_total ρ (549/32000) with cut20 | cut20
                    · have c := w.box cut12 cut20 cut18 hu
                      window_cell 1 2 w c first last
                    · have c := w.box cut20 cut16 cut18 hu
                      window_cell 1 2 w c first last
                · have c := w.box cut16 cut8 cut14 hu
                  window_cell 1 2 w c first last
        · rcases le_total τ (601/1600) with cut10 | cut10
          · have c := w.box cut8 cut4 cut6 cut10
            window_cell 1 2 w c first last
          · rcases le_total ρ (39/1600) with cut12 | cut12
            · rcases le_total τ (253/640) with cut14 | cut14
              · have c := w.box cut8 cut12 cut10 cut14
                window_cell 1 2 w c first last
              · rcases le_total ρ (357/16000) with cut16 | cut16
                · have c := w.box cut8 cut16 cut14 hu
                  window_cell 1 2 w c first last
                · have c := w.box cut16 cut12 cut14 hu
                  window_cell 1 2 w c first last
            · have c := w.box cut12 cut4 cut10 hu
              window_cell 1 2 w c first last
    · rcases le_total τ (269/800) with cut6 | cut6
      · have c := w.box cut4 hR cut2 cut6
        window_cell 1 2 w c first last
      · rcases le_total ρ (147/4000) with cut8 | cut8
        · have c := w.box cut4 cut8 cut6 hu
          window_cell 1 2 w c first last
        · have c := w.box cut8 hR cut6 hu
          window_cell 1 2 w c first last

private theorem window_2_2 {F B ρ τ ε} (w : PeakWindow 2 2 F B ρ τ ε)
    (hr : 3/250 ≤ ρ) (hR : ρ ≤ 3/125) (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200)
    (first : F 2 ≤ B 2) (last : B 6 < F 4) : False := by
  rcases le_total τ (103/400) with cut2 | cut2
  · have c := w.box hr hR hl cut2
    window_cell 2 2 w c first last
  · rcases le_total τ (269/800) with cut4 | cut4
    · have c := w.box hr hR cut2 cut4
      window_cell 2 2 w c first last
    · rcases le_total ρ (9/500) with cut6 | cut6
      · rcases le_total τ (601/1600) with cut8 | cut8
        · have c := w.box hr cut6 cut4 cut8
          window_cell 2 2 w c first last
        · rcases le_total ρ (3/200) with cut10 | cut10
          · have c := w.box hr cut10 cut8 hu
            window_cell 2 2 w c first last
          · have c := w.box cut10 cut6 cut8 hu
            window_cell 2 2 w c first last
      · have c := w.box cut6 hR cut4 hu
        window_cell 2 2 w c first last

private theorem window_2_3 {F B ρ τ ε} (w : PeakWindow 2 3 F B ρ τ ε)
    (hr : 3/250 ≤ ρ) (hR : ρ ≤ 3/125) (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200)
    (first : F 2 ≤ B 3) (last : B 7 < F 4) : False := by
  rcases le_total τ (103/400) with cut2 | cut2
  · have c := w.box hr hR hl cut2
    window_cell 2 3 w c first last
  · rcases le_total τ (269/800) with cut4 | cut4
    · have c := w.box hr hR cut2 cut4
      window_cell 2 3 w c first last
    · rcases le_total ρ (9/500) with cut6 | cut6
      · have c := w.box hr cut6 cut4 hu
        window_cell 2 3 w c first last
      · have c := w.box cut6 hR cut4 hu
        window_cell 2 3 w c first last

private theorem window_2_4 {F B ρ τ ε} (w : PeakWindow 2 4 F B ρ τ ε)
    (hr : 3/250 ≤ ρ) (hR : ρ ≤ 3/125) (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200)
    (first : F 2 ≤ B 4) (last : B 8 < F 4) : False := by
  rcases le_total τ (103/400) with cut2 | cut2
  · have c := w.box hr hR hl cut2
    window_cell 2 4 w c first last
  · rcases le_total τ (269/800) with cut4 | cut4
    · have c := w.box hr hR cut2 cut4
      window_cell 2 4 w c first last
    · have c := w.box hr hR cut4 hu
      window_cell 2 4 w c first last

private theorem window_3_2 {F B ρ τ ε} (w : PeakWindow 3 2 F B ρ τ ε)
    (hr : 3/250 ≤ ρ) (hR : ρ ≤ 3/200) (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200)
    (first : F 3 ≤ B 2) (last : B 6 < F 5) : False := by
  have c := w.box hr hR hl hu
  window_cell 3 2 w c first last

private theorem window_3_3 {F B ρ τ ε} (w : PeakWindow 3 3 F B ρ τ ε)
    (hr : 3/250 ≤ ρ) (hR : ρ ≤ 3/200) (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200)
    (first : F 3 ≤ B 3) (last : B 7 < F 5) : False := by
  have c := w.box hr hR hl hu
  window_cell 3 3 w c first last

private theorem window_3_4 {F B ρ τ ε} (w : PeakWindow 3 4 F B ρ τ ε)
    (hr : 3/250 ≤ ρ) (hR : ρ ≤ 3/200) (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200)
    (first : F 3 ≤ B 4) (last : B 8 < F 5) : False := by
  have c := w.box hr hR hl hu
  window_cell 3 4 w c first last

private theorem window_3_5 {F B ρ τ ε} (w : PeakWindow 3 5 F B ρ τ ε)
    (hr : 3/250 ≤ ρ) (hR : ρ ≤ 3/200) (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200)
    (first : F 3 ≤ B 5) (last : B 9 < F 5) : False := by
  have c := w.box hr hR hl hu
  window_cell 3 5 w c first last

private theorem window_3_6 {F B ρ τ ε} (w : PeakWindow 3 6 F B ρ τ ε)
    (hr : 3/250 ≤ ρ) (hR : ρ ≤ 3/200) (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200)
    (first : F 3 ≤ B 6) (last : B 10 < F 5) : False := by
  have c := w.box hr hR hl hu
  window_cell 3 6 w c first last

end

theorem PeakWindow.exclude {s j F B ρ τ ε} (w : PeakWindow s j F B ρ τ ε)
    (hs : 1 ≤ s ∧ s ≤ 3) (hj : 2 ≤ j ∧ j ≤ 2*s) (hr : 3/250 ≤ ρ)
    (hR : ρ ≤ 9/200) (r2 : 2 ≤ s → ρ ≤ 3/125) (r3 : 3 ≤ s → ρ ≤ 3/200)
    (hl : 1/10 ≤ τ) (hu : τ ≤ 83/200) (first : F s ≤ B j) (last : B (j+4) < F (s+2)) : False := by
  obtain ⟨_,_⟩ := hs
  obtain ⟨_,_⟩ := hj
  interval_cases s <;> interval_cases j
  · exact window_1_2 w hr hR hl hu first last
  · exact window_2_2 w hr (r2 (by decide)) hl hu first last
  · exact window_2_3 w hr (r2 (by decide)) hl hu first last
  · exact window_2_4 w hr (r2 (by decide)) hl hu first last
  · exact window_3_2 w hr (r3 (by decide)) hl hu first last
  · exact window_3_3 w hr (r3 (by decide)) hl hu first last
  · exact window_3_4 w hr (r3 (by decide)) hl hu first last
  · exact window_3_5 w hr (r3 (by decide)) hl hu first last
  · exact window_3_6 w hr (r3 (by decide)) hl hu first last

end F4Support.SquareMQ
