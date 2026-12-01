import F4Proofs.Foundations.Monomials

namespace F4Support

open Finset
open Mono
open scoped Classical

namespace Pairs

variable {n : ℕ}

def mlcm (a b : Mono n) : Mono n := fun i => max (a i) (b i)

theorem mlcm_apply (a b : Mono n) (i : Fin n) : mlcm a b i = max (a i) (b i) := rfl

theorem le_mlcm_left (a b : Mono n) : a ≤ mlcm a b := fun i => le_max_left _ _

theorem le_mlcm_right (a b : Mono n) : b ≤ mlcm a b := fun i => le_max_right _ _

theorem mlcm_le {a b c : Mono n} (ha : a ≤ c) (hb : b ≤ c) : mlcm a b ≤ c :=
  fun i => max_le (ha i) (hb i)

theorem mlcm_comm (a b : Mono n) : mlcm a b = mlcm b a := by
  funext i
  show max (a i) (b i) = max (b i) (a i)
  exact max_comm _ _

def mdiv (L u : Mono n) : Mono n := fun i => L i - u i

theorem mdiv_apply (L u : Mono n) (i : Fin n) : mdiv L u i = L i - u i := rfl

theorem deg_peel (t : Fin n) (g : Mono n) :
    g.deg = (∑ i ∈ univ.erase t, g i) + g t := by
  classical
  unfold Mono.deg
  rw [← Finset.sum_erase_add _ _ (mem_univ t)]

theorem le_deg (w : Mono n) (i : Fin n) : w i ≤ w.deg := by
  classical
  unfold Mono.deg
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem exists_pos_of_deg {w : Mono n} (h : 1 ≤ w.deg) : ∃ i : Fin n, 0 < w i := by
  classical
  by_contra hno
  push Not at hno
  have hz : w.deg = 0 := by
    unfold Mono.deg
    exact Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hno i)
  omega

theorem deg_sub_single (w : Mono n) (t : Fin n) (a : ℕ) (h : a ≤ w t) :
    Mono.deg (fun i => if i = t then w i - a else w i) = w.deg - a := by
  classical
  have h1 := deg_peel t w
  have h2 := deg_peel t (fun i => if i = t then w i - a else w i)
  have hoff : ∑ i ∈ univ.erase t, (if i = t then w i - a else w i)
      = ∑ i ∈ univ.erase t, w i :=
    Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
  simp only at h2
  rw [hoff] at h2
  have h3 : Mono.deg (fun i => if i = t then w i - a else w i)
      = (∑ i ∈ univ.erase t, w i) + (w t - a) := by simpa using h2
  omega

theorem deg_mdiv {L u : Mono n} (h : u ≤ L) : u.deg + (mdiv L u).deg = L.deg := by
  classical
  show u.deg + (∑ i, (L i - u i)) = L.deg
  unfold Mono.deg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : u i ≤ L i := h i
  omega

theorem supp_mdiv_lcm_left {u v : Mono n} {i : Fin n}
    (hi : 0 < mdiv (mlcm u v) u i) : u i < v i := by
  have h : 0 < max (u i) (v i) - u i := hi
  rcases max_cases (u i) (v i) with ⟨he, hb⟩ | ⟨he, hb⟩
  · rw [he] at h; omega
  · exact hb

theorem supp_mdiv_lcm_right {u v : Mono n} {i : Fin n}
    (hi : 0 < mdiv (mlcm u v) v i) : v i < u i := by
  have h : 0 < max (u i) (v i) - v i := hi
  rcases max_cases (u i) (v i) with ⟨he, hb⟩ | ⟨he, hb⟩
  · rw [he] at h
    rcases Nat.lt_or_ge (v i) (u i) with hlt | hge
    · exact hlt
    · omega
  · rw [he] at h; omega

theorem supp_disjoint (u v : Mono n) {i : Fin n}
    (h₁ : 0 < mdiv (mlcm u v) u i) (h₂ : 0 < mdiv (mlcm u v) v i) : False := by
  have hl := supp_mdiv_lcm_left h₁
  have hr := supp_mdiv_lcm_right h₂
  omega

theorem lcm_eq_left {u v : Mono n} {i : Fin n} (hi : 0 < mdiv (mlcm u v) v i) :
    mlcm u v i = u i := by
  have h := supp_mdiv_lcm_right hi
  show max (u i) (v i) = u i
  exact max_eq_left (le_of_lt h)

theorem lcm_eq_right {u v : Mono n} {i : Fin n} (hi : 0 < mdiv (mlcm u v) u i) :
    mlcm u v i = v i := by
  have h := supp_mdiv_lcm_left hi
  show max (u i) (v i) = v i
  exact max_eq_right (le_of_lt h)

theorem move_self (w : Mono n) (t c : Fin n) : move w t c t = w t - 1 := by
  simp [move]

theorem move_other (w : Mono n) {t c : Fin n} (h : t ≠ c) : move w t c c = w c + 1 := by
  simp [move, Ne.symm h]

theorem move_ne (w : Mono n) {t c j : Fin n} (h1 : j ≠ t) (h2 : j ≠ c) :
    move w t c j = w j := by
  simp [move, h1, h2]

def IdealStable (J : Set (Mono n)) : Prop :=
  ∀ ⦃w : Mono n⦄, w ∈ J → ∀ ⦃t c : Fin n⦄, (c : ℕ) < (t : ℕ) → 0 < w t →
    move w t c ∈ J

/-- Abstract consequences of the paper's degree-ordered insertion update.
This is not an implementation of that update: degree completion and chain
filtering must supply `hsel_gen` and `hdiscard` for an actual run. -/
structure GMUpdate (n : ℕ) where

  J : Set (Mono n)

  gen : Set (Mono n)

  Sel : ℕ → Set (Mono n × Mono n)

  hstable : IdealStable J
  hgen_mem : ∀ {g}, g ∈ gen → g ∈ J

  hgen_min : ∀ {g g'}, g ∈ gen → g' ∈ gen → g ≤ g' → g = g'

  hgen_div : ∀ {w}, w ∈ J → ∃ g ∈ gen, g ≤ w

  hsel_gen : ∀ {d u v}, (u, v) ∈ Sel d → u ∈ gen ∧ v ∈ gen ∧ u ≠ v

  hsel_deg : ∀ {d u v}, (u, v) ∈ Sel d → (mlcm u v).deg = d

  hdiscard : ∀ {d u v}, (u, v) ∈ Sel d → ∀ {h}, h ∈ gen → h ≠ u → h ≠ v →
    h ≤ mlcm u v → h.deg + 2 ≤ d →
    mlcm u h = mlcm u v ∨ mlcm v h = mlcm u v

variable (G : GMUpdate n)

theorem kill {d : ℕ} {u v : Mono n} (hsel : (u, v) ∈ G.Sel d)
    (hq2 : 2 ≤ (mdiv (mlcm u v) v).deg)
    {c t : Fin n} (hc : 0 < mdiv (mlcm u v) v c) (ht : 0 < mdiv (mlcm u v) u t)
    (hct : (c : ℕ) < (t : ℕ)) : False := by
  classical
  obtain ⟨hu, hv, huv⟩ := G.hsel_gen hsel
  have htc : t ≠ c := fun hcontra => by rw [hcontra] at hct; omega
  have htv : u t < v t := supp_mdiv_lcm_left ht
  have htpos : 0 < v t := by omega
  have hcv : v c < u c := supp_mdiv_lcm_right hc
  have hcL : v c < mlcm u v c := by
    show v c < max (u c) (v c)
    omega
  have hmJ : move v t c ∈ G.J := G.hstable (G.hgen_mem hv) hct htpos
  have hmdeg : (move v t c).deg = v.deg := deg_move v htc htpos
  have hmL : move v t c ≤ mlcm u v := move_le (le_mlcm_right u v) hcL
  have hLdeg : (mlcm u v).deg = d := G.hsel_deg hsel
  have hvL : v.deg + (mdiv (mlcm u v) v).deg = (mlcm u v).deg :=
    deg_mdiv (le_mlcm_right u v)
  have hxcv : ∀ i : Fin n, move v t c i ≤ v i + (if i = c then 1 else 0) := by
    intro i
    by_cases h2 : i = c
    · have hv1 : move v t c i = v i + 1 := by
        rw [h2]; exact move_other v htc
      have h1 : (if i = c then (1 : ℕ) else 0) = 1 := if_pos h2
      exact le_of_eq (by rw [hv1, h1])
    · rw [if_neg h2, Nat.add_zero]
      by_cases h1 : i = t
      · have hv1 : move v t c i = v i - 1 := by
          rw [h1]; exact move_self v t c
        rw [hv1]
        exact Nat.sub_le _ _
      · exact le_of_eq (move_ne v h1 h2)
  have hbound : ∀ w : Mono n, (∀ i, w i ≤ v i + (if i = c then 1 else 0)) →
      w = mlcm u v → False := by
    intro w hw hweq
    have hle : ∀ i : Fin n, mdiv (mlcm u v) v i ≤ (if i = c then 1 else 0) := by
      intro i
      have h1 : mlcm u v i ≤ v i + (if i = c then 1 else 0) := by
        rw [← hweq]; exact hw i
      have h2 : mdiv (mlcm u v) v i = mlcm u v i - v i := rfl
      by_cases hic : i = c
      · rw [if_pos hic] at h1 ⊢; omega
      · rw [if_neg hic] at h1 ⊢; omega
    have hsum : (mdiv (mlcm u v) v).deg ≤ ∑ i : Fin n, (if i = c then 1 else 0) := by
      show (∑ i, mdiv (mlcm u v) v i) ≤ _
      exact Finset.sum_le_sum fun i _ => hle i
    have hone : (∑ i : Fin n, (if i = c then (1 : ℕ) else 0)) = 1 := by
      rw [Finset.sum_ite_eq' univ c fun _ => (1 : ℕ)]
      simp
    omega
  obtain ⟨h₀, hh₀gen, hh₀le⟩ := G.hgen_div hmJ
  have hh₀L : h₀ ≤ mlcm u v := le_trans hh₀le hmL
  have hh₀deg : h₀.deg + 2 ≤ d := by
    have hd : h₀.deg ≤ (move v t c).deg := by
      unfold Mono.deg
      exact Finset.sum_le_sum fun i _ => hh₀le i
    omega
  have hh₀xcv : ∀ i : Fin n, h₀ i ≤ v i + (if i = c then 1 else 0) :=
    fun i => le_trans (hh₀le i) (hxcv i)
  have hh₀v : h₀ ≠ v := by
    intro hcontra
    have hle : h₀ t ≤ move v t c t := hh₀le t
    have hval : move v t c t = v t - 1 := move_self v t c
    rw [hcontra] at hle
    omega
  have hh₀u : h₀ ≠ u := by
    intro hcontra
    refine hbound (mlcm u v) (fun i => ?_) rfl
    show max (u i) (v i) ≤ v i + (if i = c then 1 else 0)
    refine max_le ?_ ?_
    · rw [← hcontra]; exact hh₀xcv i
    · by_cases hic : i = c
      · rw [if_pos hic]; omega
      · rw [if_neg hic]; omega
  rcases G.hdiscard hsel hh₀gen hh₀u hh₀v hh₀L hh₀deg with hcase | hcase
  · -- at index `t`: `h₀ t ≤ v t − 1 < v t = L t`, and `u t < v t`
    have e2 : mlcm u h₀ t = max (u t) (h₀ t) := rfl
    have e3 : mlcm u v t = v t := lcm_eq_right ht
    have key : max (u t) (h₀ t) = v t := by rw [← e2, hcase, e3]
    have hle : h₀ t ≤ v t - 1 := by
      have h1 : h₀ t ≤ move v t c t := hh₀le t
      have h2 : move v t c t = v t - 1 := move_self v t c
      omega
    rcases max_cases (u t) (h₀ t) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he] at key; omega
    · rw [he] at key; omega
  · -- `lcm(v, h₀) ≤ x_c · v`, so it cannot be the lcm
    refine hbound (mlcm v h₀) (fun i => ?_) hcase
    show max (v i) (h₀ i) ≤ v i + (if i = c then 1 else 0)
    refine max_le ?_ (hh₀xcv i)
    by_cases hic : i = c
    · rw [if_pos hic]; omega
    · rw [if_neg hic]; omega

def mirror (G : GMUpdate n) : GMUpdate n where
  J := G.J
  gen := G.gen
  Sel := fun d => {p | (p.2, p.1) ∈ G.Sel d}
  hstable := G.hstable
  hgen_mem := G.hgen_mem
  hgen_min := G.hgen_min
  hgen_div := G.hgen_div
  hsel_gen := fun {d u v} h => by
    obtain ⟨h1, h2, h3⟩ := G.hsel_gen (show (v, u) ∈ G.Sel d from h)
    exact ⟨h2, h1, Ne.symm h3⟩
  hsel_deg := fun {d u v} h => by
    have hd := G.hsel_deg (show (v, u) ∈ G.Sel d from h)
    rwa [mlcm_comm u v]
  hdiscard := fun {d u v} hsel {h} hg hu hv hle hdeg => by
    have hcomm : mlcm v u = mlcm u v := mlcm_comm v u
    have hle' : h ≤ mlcm v u := by rw [hcomm]; exact hle
    have hd := G.hdiscard (show (v, u) ∈ G.Sel d from hsel) hg hv hu hle' hdeg
    rw [hcomm] at hd
    exact hd.symm

theorem kill' {d : ℕ} {u v : Mono n} (hsel : (u, v) ∈ G.Sel d)
    (hp2 : 2 ≤ (mdiv (mlcm u v) u).deg)
    {c t : Fin n} (hc : 0 < mdiv (mlcm u v) u c) (ht : 0 < mdiv (mlcm u v) v t)
    (hct : (c : ℕ) < (t : ℕ)) : False := by
  have hcomm : mlcm v u = mlcm u v := mlcm_comm v u
  have hsel' : (v, u) ∈ (mirror G).Sel d := show (u, v) ∈ G.Sel d from hsel
  refine kill (mirror G) hsel' ?_ ?_ ?_ hct
  · rw [hcomm]; exact hp2
  · rw [hcomm]; exact hc
  · rw [hcomm]; exact ht

theorem cofactor_deg_one {d : ℕ} {u v : Mono n} (hsel : (u, v) ∈ G.Sel d) :
    (mdiv (mlcm u v) u).deg = 1 ∨ (mdiv (mlcm u v) v).deg = 1 := by
  classical
  obtain ⟨hu, hv, huv⟩ := G.hsel_gen hsel
  have hpne : ∃ i, 0 < mdiv (mlcm u v) u i := by
    by_contra hno
    push Not at hno
    have hUL : u = mlcm u v := by
      funext i
      have h1 : u i ≤ mlcm u v i := le_mlcm_left u v i
      have h2 : mlcm u v i - u i = 0 := Nat.le_zero.mp (hno i)
      exact le_antisymm h1 (Nat.le_of_sub_eq_zero h2)
    have hvu : v ≤ u := by rw [hUL]; exact le_mlcm_right u v
    exact huv (G.hgen_min hv hu hvu).symm
  have hqne : ∃ i, 0 < mdiv (mlcm u v) v i := by
    by_contra hno
    push Not at hno
    have hVL : v = mlcm u v := by
      funext i
      have h1 : v i ≤ mlcm u v i := le_mlcm_right u v i
      have h2 : mlcm u v i - v i = 0 := Nat.le_zero.mp (hno i)
      exact le_antisymm h1 (Nat.le_of_sub_eq_zero h2)
    have huv' : u ≤ v := by rw [hVL]; exact le_mlcm_left u v
    exact huv (G.hgen_min hu hv huv')
  by_contra hcon
  push Not at hcon
  obtain ⟨hp1, hq1⟩ := hcon
  have hpge : 2 ≤ (mdiv (mlcm u v) u).deg := by
    obtain ⟨i, hi⟩ := hpne
    have hle := le_deg (mdiv (mlcm u v) u) i
    omega
  have hqge : 2 ≤ (mdiv (mlcm u v) v).deg := by
    obtain ⟨i, hi⟩ := hqne
    have hle := le_deg (mdiv (mlcm u v) v) i
    omega
  obtain ⟨c0, hc0⟩ := hqne   -- `c0 ∈ supp (L / v)`
  obtain ⟨t0, ht0⟩ := hpne   -- `t0 ∈ supp (L / u)`
  rcases Nat.lt_trichotomy (c0 : ℕ) (t0 : ℕ) with hlt | heq | hgt
  · exact kill G hsel hqge hc0 ht0 hlt
  · -- the same index would be in both supports, which are disjoint
    have hteq : t0 = c0 := Fin.ext heq.symm
    have ht0' : 0 < mdiv (mlcm u v) u c0 := by rw [← hteq]; exact ht0
    exact supp_disjoint u v ht0' hc0
  · exact kill' G hsel hpge ht0 hc0 hgt

theorem type_one {d : ℕ} {u v : Mono n} (hsel : (u, v) ∈ G.Sel d) :
    ∃ g ∈ ({u, v} : Set (Mono n)), ∃ k : Fin n,
      g.deg + 1 = d ∧ mlcm u v = fun i => g i + if i = k then 1 else 0 := by
  classical
  have hLdeg : (mlcm u v).deg = d := G.hsel_deg hsel
  have hsplit : ∀ {w : Mono n}, w ≤ mlcm u v → (mdiv (mlcm u v) w).deg = 1 →
      ∃ k : Fin n, w.deg + 1 = d ∧
        mlcm u v = fun i => w i + if i = k then 1 else 0 := by
    intro w hw hdeg1
    obtain ⟨k, hk⟩ := exists_pos_of_deg (by omega : 1 ≤ (mdiv (mlcm u v) w).deg)
    have hone : ∀ i : Fin n, mdiv (mlcm u v) w i = if i = k then 1 else 0 := by
      intro i
      by_cases hik : i = k
      · rw [if_pos hik]
        have hle := le_deg (mdiv (mlcm u v) w) i
        have hpos : 0 < mdiv (mlcm u v) w i := by rw [hik]; exact hk
        omega
      · rw [if_neg hik]
        by_contra hne
        have hpos : 0 < mdiv (mlcm u v) w i := Nat.pos_of_ne_zero hne
        have hpair : (∑ j ∈ univ.erase i, mdiv (mlcm u v) w j) + mdiv (mlcm u v) w i
            = ∑ j, mdiv (mlcm u v) w j :=
          Finset.sum_erase_add _ _ (mem_univ i)
        have hk' : mdiv (mlcm u v) w k ≤ ∑ j ∈ univ.erase i, mdiv (mlcm u v) w j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨fun hcon => hik hcon.symm, mem_univ k⟩)
        have hdefdeg : (mdiv (mlcm u v) w).deg = ∑ j, mdiv (mlcm u v) w j := rfl
        omega
    refine ⟨k, ?_, ?_⟩
    · have hd := deg_mdiv hw
      omega
    · funext i
      show mlcm u v i = w i + (if i = k then 1 else 0)
      have h1 : w i ≤ mlcm u v i := hw i
      have h2 : mlcm u v i - w i = (if i = k then 1 else 0) := hone i
      by_cases hik : i = k
      · rw [if_pos hik] at h2 ⊢; omega
      · rw [if_neg hik] at h2 ⊢; omega
  rcases cofactor_deg_one G hsel with h | h
  · obtain ⟨k, hk1, hk2⟩ := hsplit (le_mlcm_left u v) h
    exact ⟨u, by simp, k, hk1, hk2⟩
  · obtain ⟨k, hk1, hk2⟩ := hsplit (le_mlcm_right u v) h
    exact ⟨v, by simp, k, hk1, hk2⟩

theorem seed_witness {d : ℕ} {u v : Mono n} (hsel : (u, v) ∈ G.Sel d) (hd : 2 ≤ d) :
    ∃ w : Mono n, w.deg + 2 = d ∧ w ≤ mlcm u v ∧
      ∃ g ∈ ({u, v} : Set (Mono n)), ∃ a : Fin n, 0 < g a ∧
        w = fun i => g i - if i = a then 1 else 0 := by
  classical
  obtain ⟨g, hg, k, hgdeg, hL⟩ := type_one G hsel
  obtain ⟨a, ha⟩ := exists_pos_of_deg (by omega : 1 ≤ g.deg)
  refine ⟨fun i => g i - if i = a then 1 else 0, ?_, ?_, g, hg, a, ha, rfl⟩
  · -- the degree drops by exactly one
    have heq : (fun i => g i - if i = a then 1 else 0)
        = (fun i : Fin n => if i = a then g i - 1 else g i) := by
      funext i
      by_cases h : i = a <;> simp [h]
    have hd1 : Mono.deg (fun i : Fin n => if i = a then g i - 1 else g i) = g.deg - 1 :=
      deg_sub_single g a 1 ha
    have hga : g a ≤ g.deg := le_deg g a
    rw [heq, hd1]
    omega
  · intro i
    show (g i - if i = a then 1 else 0) ≤ mlcm u v i
    have h1 : mlcm u v i = g i + (if i = k then 1 else 0) := by rw [hL]
    have h2 : (g i - if i = a then 1 else 0) ≤ g i := Nat.sub_le _ _
    have h3 : g i ≤ mlcm u v i := by
      rw [h1]
      exact Nat.le_add_right _ _
    exact le_trans h2 h3

end Pairs

end F4Support
