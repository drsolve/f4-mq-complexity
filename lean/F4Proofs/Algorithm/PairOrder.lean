import F4Proofs.Algorithm.Pairs

namespace F4Support
namespace Pairs

open Finset
open Mono
open scoped Classical

variable {n : ℕ}

theorem mdiv_eq_single {L w : Mono n} (hw : w ≤ L) (h1 : (mdiv L w).deg = 1) :
    ∃ k : Fin n, L = fun i => w i + if i = k then 1 else 0 := by
  classical
  obtain ⟨k, hk⟩ := exists_pos_of_deg (by omega : 1 ≤ (mdiv L w).deg)
  have hone : ∀ i : Fin n, mdiv L w i = if i = k then 1 else 0 := by
    intro i
    by_cases hik : i = k
    · rw [if_pos hik]
      have hle := le_deg (mdiv L w) i
      have hpos : 0 < mdiv L w i := by rw [hik]; exact hk
      omega
    · rw [if_neg hik]
      by_contra hne
      have hpos : 0 < mdiv L w i := Nat.pos_of_ne_zero hne
      have hpair : (∑ j ∈ univ.erase i, mdiv L w j) + mdiv L w i
          = ∑ j, mdiv L w j := Finset.sum_erase_add _ _ (mem_univ i)
      have hk' : mdiv L w k ≤ ∑ j ∈ univ.erase i, mdiv L w j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨fun hcon => hik hcon.symm, mem_univ k⟩)
      have hdefdeg : (mdiv L w).deg = ∑ j, mdiv L w j := rfl
      omega
  refine ⟨k, ?_⟩
  funext i
  have hwi : w i ≤ L i := hw i
  have h2 : L i - w i = (if i = k then 1 else 0) := hone i
  show L i = w i + (if i = k then 1 else 0)
  by_cases hik : i = k
  · rw [if_pos hik] at h2 ⊢; omega
  · rw [if_neg hik] at h2 ⊢; omega

variable (G : GMUpdate n)

/-- The later endpoint supplies the type-one factor, with a strictly larger
variable in its support. Equal degrees are inserted in descending grevlex. -/
theorem type_one_later_right {d : ℕ} {u v : Mono n} (hsel : (u, v) ∈ G.Sel d)
    (horder : u.deg = v.deg → dle v u)
    (hq1 : (mdiv (mlcm u v) v).deg = 1) :
    v.deg + 1 = d ∧ ∃ k : Fin n,
      mlcm u v = (fun i => v i + if i = k then 1 else 0) ∧
      ∃ t : Fin n, (k : ℕ) < (t : ℕ) ∧ 0 < v t := by
  classical
  obtain ⟨hu, hv, huv⟩ := G.hsel_gen hsel
  have hLd : (mlcm u v).deg = d := G.hsel_deg hsel
  obtain ⟨c, hc⟩ := mdiv_eq_single (le_mlcm_right u v) hq1
  have hLc : mlcm u v c = v c + 1 := by rw [hc]; simp
  have hcpos : 0 < mdiv (mlcm u v) v c := by
    show 0 < mlcm u v c - v c
    omega
  have hvdeg : v.deg + 1 = d := by
    have h := deg_mdiv (le_mlcm_right u v); omega
  by_cases hex : ∃ t : Fin n, (c : ℕ) < (t : ℕ) ∧ 0 < v t
  · exact ⟨hvdeg, c, hc, hex⟩
  have hex' : ∀ t : Fin n, (c : ℕ) < (t : ℕ) → v t = 0 := by
    intro t ht
    by_contra hne
    exact hex ⟨t, ht, Nat.pos_of_ne_zero hne⟩
  have hplt : ∀ i : Fin n, 0 < mdiv (mlcm u v) u i → (i : ℕ) < (c : ℕ) := by
    intro i hi
    have hvi : u i < v i := supp_mdiv_lcm_left hi
    have hvpos : 0 < v i := by omega
    have hne : i ≠ c := by
      intro hcon
      have hi' : 0 < mdiv (mlcm u v) u c := by rw [← hcon]; exact hi
      exact supp_disjoint u v hi' hcpos
    have hnat : (i : ℕ) ≠ (c : ℕ) := fun hcon => hne (Fin.ext hcon)
    have hnotgt : ¬ ((c : ℕ) < (i : ℕ)) := by
      intro hlt; have := hex' i hlt; omega
    omega
  have hpne : ∃ i, 0 < mdiv (mlcm u v) u i := by
    by_contra hno
    have hno' : ∀ i : Fin n, mdiv (mlcm u v) u i = 0 := fun i => by
      by_contra hne
      exact hno ⟨i, Nat.pos_of_ne_zero hne⟩
    have hUL : u = mlcm u v := by
      funext i
      have h1 : u i ≤ mlcm u v i := le_mlcm_left u v i
      have h2 : mlcm u v i - u i = 0 := by
        have h := hno' i
        rwa [mdiv_apply] at h
      omega
    have hvu : v ≤ u := by rw [hUL]; exact le_mlcm_right u v
    exact huv (G.hgen_min hv hu hvu).symm
  have hp1 : (mdiv (mlcm u v) u).deg = 1 := by
    obtain ⟨i0, hi0⟩ := hpne
    have hge : 1 ≤ (mdiv (mlcm u v) u).deg := by
      have := le_deg (mdiv (mlcm u v) u) i0; omega
    by_contra hne
    have hge2 : 2 ≤ (mdiv (mlcm u v) u).deg := by omega
    exact kill' G hsel hge2 hi0 hcpos (hplt i0 hi0)
  obtain ⟨c2, hc2⟩ := mdiv_eq_single (le_mlcm_left u v) hp1
  have hLc2 : mlcm u v c2 = u c2 + 1 := by rw [hc2]; simp
  have hc2pos : 0 < mdiv (mlcm u v) u c2 := by
    show 0 < mlcm u v c2 - u c2
    omega
  have hudeg : u.deg + 1 = d := by
    have h := deg_mdiv (le_mlcm_left u v); omega
  have hlt : (c2 : ℕ) < (c : ℕ) := hplt c2 hc2pos
  have heq : u.deg = v.deg := by omega
  have huvlt : dlt u v := (dlt_iff_exists_exp heq).mpr ⟨c,
    supp_mdiv_lcm_right hcpos, by
      intro j hj
      have hjc : j ≠ c := by intro h; subst j; omega
      have hjc2 : j ≠ c2 := by intro h; subst j; omega
      have h1 := congrFun hc j
      have h2 := congrFun hc2 j
      simp only [if_neg hjc, if_neg hjc2, Nat.add_zero] at h1 h2
      exact h2.symm.trans h1⟩
  exfalso
  rcases horder heq with h | h
  · exact dlt_asymm huvlt h
  · exact dlt_irrefl u (h ▸ huvlt)

/-- Degree-ordered insertion orients the cofactor of degree one toward the
later endpoint. -/
theorem type_one_later {d : ℕ} {u v : Mono n} (hsel : (u, v) ∈ G.Sel d)
    (hdegree : u.deg ≤ v.deg) (horder : u.deg = v.deg → dle v u) :
    v.deg + 1 = d ∧ ∃ k : Fin n,
      mlcm u v = (fun i => v i + if i = k then 1 else 0) ∧
      ∃ t : Fin n, (k : ℕ) < (t : ℕ) ∧ 0 < v t := by
  apply type_one_later_right G hsel horder
  rcases cofactor_deg_one G hsel with h | h
  · have hu := deg_mdiv (le_mlcm_left u v)
    have hv := deg_mdiv (le_mlcm_right u v)
    have hpos : 0 < (mdiv (mlcm u v) v).deg := by
      by_contra hz
      have hz' : (mdiv (mlcm u v) v).deg = 0 := by omega
      have hle : u ≤ v := by
        intro i
        have hb := le_deg (mdiv (mlcm u v) v) i
        have ha := le_mlcm_left u v i
        rw [hz'] at hb
        change mlcm u v i - v i ≤ 0 at hb
        change u i ≤ mlcm u v i at ha
        change u i ≤ v i
        omega
      obtain ⟨hugen, hvgen, hne⟩ := G.hsel_gen hsel
      exact hne (G.hgen_min hugen hvgen hle)
    omega
  · exact h

end Pairs
end F4Support
