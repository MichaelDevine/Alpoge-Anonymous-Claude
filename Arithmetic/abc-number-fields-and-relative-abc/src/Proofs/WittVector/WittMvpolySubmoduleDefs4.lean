import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.WittVector.WittMvpolyLocalization3
import Proofs.General.AuxLeLemmas155
import Proofs.WittVector.WittMvpolyMatrix79

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

section Truncated
variable {R : Type} [CommRing R]

private structure AuxNs1609 (P : R → Prop) : Prop where
  one : P 1
  add : ∀ a b, P a → P b → P (a + b)
  neg : ∀ a, P a → P (-a)
  mul : ∀ a b, P a → P b → P (a * b)

variable {P : R → Prop} {h : R}

private lemma AuxNs1609.aux_sym_256 (hP : AuxNs1609 P) : P 0 := by
  simpa using hP.add 1 (-1) hP.one (hP.neg 1 hP.one)

private lemma AuxNs1609.aux_sym_60 (hP : AuxNs1609 P) {a b : R} (ha : P a) (hb : P b) : P (a - b) := by
  rw [sub_eq_add_neg]
  exact hP.add _ _ ha (hP.neg _ hb)

private lemma AuxNs1609.aux_lem_279 (hP : AuxNs1609 P) (z : ℤ) : P (z : R) := by
  refine Int.induction_on z ?_ ?_ ?_
  · rw [Int.cast_zero]
    exact hP.aux_sym_256
  · intro i hi
    rw [Int.cast_add, Int.cast_one]
    exact hP.add _ _ hi hP.one
  · intro i hi
    rw [Int.cast_sub, Int.cast_one]
    exact hP.aux_sym_60 hi hP.one

private lemma AuxNs1609.pow (hP : AuxNs1609 P) {a : R} (ha : P a) : ∀ k : ℕ, P (a ^ k)
  | 0 => by
    rw [pow_zero]
    exact hP.one
  | k + 1 => by
    rw [pow_succ]
    exact hP.mul _ _ (hP.pow ha k) ha

private lemma AuxNs1609.aux_eq_lem_1027 (hP : AuxNs1609 P) (hh : P h) (a : ℤ) {q : R} (hq : P q) :
    ∀ k : ℕ, ∃ q', P q' ∧
      (1 + (a : R) * h + h ^ 2 * q) ^ k = 1 + (((k : ℤ) * a : ℤ) : R) * h + h ^ 2 * q'
  | 0 => ⟨0, hP.aux_sym_256, by simp⟩
  | k + 1 => by
    obtain ⟨q', hq', e⟩ := hP.aux_eq_lem_1027 hh a hq k
    have hx : P (1 + (a : R) * h + h ^ 2 * q) :=
      hP.add _ _ (hP.add _ _ hP.one (hP.mul _ _ (hP.aux_lem_279 a) hh)) (hP.mul _ _ (hP.pow hh 2) hq)
    refine ⟨q + (((k : ℤ) * a ^ 2 : ℤ) : R) + (((k : ℤ) * a : ℤ) : R) * h * q +
      q' * (1 + (a : R) * h + h ^ 2 * q), ?_, ?_⟩
    · exact hP.add _ _ (hP.add _ _ (hP.add _ _ hq (hP.aux_lem_279 _))
        (hP.mul _ _ (hP.mul _ _ (hP.aux_lem_279 _) hh) hq)) (hP.mul _ _ hq' hx)
    · rw [pow_succ, e]
      push_cast
      ring

private lemma AuxNs1609.finset_sum_eq_lem_47 (hP : AuxNs1609 P) (hh : P h) :
    ∀ k : ℕ, ∃ g, P g ∧ ∑ i ∈ Finset.range (k + 2), (-h) ^ i = 1 + ((-1 : ℤ) : R) * h + h ^ 2 * g
  | 0 => ⟨0, hP.aux_sym_256, by simp [Finset.sum_range_succ]⟩
  | k + 1 => by
    obtain ⟨g, hg, e⟩ := hP.finset_sum_eq_lem_47 hh k
    refine ⟨g + (-h) ^ k, hP.add _ _ hg (hP.pow (hP.neg _ hh) k), ?_⟩
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_range_succ, e]
    ring

private lemma AuxNs1609.finset_sum_mem_lem_65 (hP : AuxNs1609 P) (hh : P h) (e : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c, P c ∧ (1 + h) ^ (-e).toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ e.toNat =
      1 - (e : R) * h + h ^ 2 * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨g, hg, h_step_37178⟩ := hP.finset_sum_eq_lem_47 hh k
  rw [h_step_37178]
  rcases le_or_gt 0 e with he | he
  · rw [Int.toNat_eq_zero.2 (by omega), pow_zero, one_mul]
    obtain ⟨q, hq, eq⟩ := hP.aux_eq_lem_1027 hh (-1) hg e.toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show ((e.toNat : ℤ) * -1 : ℤ) = -e by rw [Int.toNat_of_nonneg he]; ring]
    push_cast
    ring
  · rw [Int.toNat_eq_zero.2 he.le, pow_zero, mul_one,
      show (1 + h) = 1 + ((1 : ℤ) : R) * h + h ^ 2 * 0 by push_cast; ring]
    obtain ⟨q, hq, eq⟩ := hP.aux_eq_lem_1027 hh 1 hP.aux_sym_256 (-e).toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show (((-e).toNat : ℤ) * 1 : ℤ) = -e by rw [Int.toNat_of_nonneg (by omega)]; ring]
    push_cast
    ring

end Truncated

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def AuxNs427 (Φ : ℤ → Submodule K S) (ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

variable {Φ : ℤ → Submodule K S} {ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}

private lemma aux_lem_15746 (γ : ℤ) : AuxNs427 (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma AuxNs427.mono (hΦ : Monotone Φ) (ha : AuxNs427 Φ ω γ a) (h : γ' ≤ γ) :
    AuxNs427 Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma coeff_lem_88 {o : κ} {j : ℕ} (hj : j < m + 1) :
    (aux_sym_3790 p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : aux_sym_384 fun _ : κ => m + 1) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma aux_lem_22968 (aux_sym_3753 : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : AuxNs427 Φ ω γ (aux_sym_3790 p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [coeff_lem_88 hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : aux_sym_384 fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using aux_sym_3753
  · exact zero_mem _

private lemma witt_ring_hom_lem_4 {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    AuxNs427 Φ ω γ (WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

private lemma of_witt_lem_38 (hΦ : Monotone Φ) (aux_sym_3753 : (1 : S) ∈ Φ 0)
    (aux_sym_1264 : ∀ γ (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs427 Φ ω γ a → AuxNs427 Φ ω γ b →
      AuxNs427 Φ ω γ (a + b) ∧ AuxNs427 Φ ω γ (-a))
    (hmul : ∀ γ γ' (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs427 Φ ω γ a →
      AuxNs427 Φ ω γ' b → AuxNs427 Φ ω (γ + γ') (a * b)) :
    AuxNs1609 (AuxNs427 (p := p) Φ ω 0) where
  one := by
    have h := witt_ring_hom_lem_4 (p := p) (Φ := Φ) (ω := ω) (γ := 0) (s := 1) fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using aux_sym_3753
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    rwa [map_one] at h
  add := fun a b ha hb => (aux_sym_1264 0 a b ha hb).1
  neg := fun a ha => (aux_sym_1264 0 a a ha ha).2
  mul := fun a b ha hb => by
    have h := hmul 0 0 a b ha hb
    rwa [add_zero] at h

omit [Fact p.Prime] in
private lemma finsupp_lem_67 {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : aux_sym_87 fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : aux_sym_384 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

end Graded

section AuxNs6116
variable (p : ℕ) [Fact p.Prime] (m δ : ℕ) (K S : Type) [Field K] [CommRing S] [Algebra K S]

private def aux_sym_1962 (u : WittVector p S) (a : ℤ) : Submodule K S :=
  if a < 0 then ⊥ else
    (submoduleDef_114 p K (m + 1) (fun _ : Unit => u) ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
      (LinearMap.mulLeft K (u.coeff 0 ^ (δ * a.toNat)))

end AuxNs6116

theorem aux_lem_19735 : auxDef_352 := by
  intro aux_sym_9614 hSub hInv p _ m Γ δ n K S ι _ _ _ _ e u u₁ J I hΓ hδ hn hu
  classical
  intro M
  obtain ⟨hmono, aux_sym_3753, h_step_33933, hgen, -⟩ := aux_sym_9614 p K (m + 1) Unit S (fun _ => u)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have h_step_36124 : u.coeff 0 ∈ submoduleDef_114 p K (m + 1) (fun _ : Unit => u) (1 / (p : ℝ) ^ m) := by
    refine hmono (le_of_eq ?_) (hgen () 0 (Nat.succ_pos m))
    rw [div_eq_div_iff (ne_of_gt (pow_pos hp _)) (ne_of_gt aux_sym_6094)]
    push_cast
    ring
  have aux_sym_5406 : ∀ k : ℕ, u.coeff 0 ^ (δ * k) ∈
      submoduleDef_114 p K (m + 1) (fun _ : Unit => u) ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [zero_mul, pow_zero]
      exact hmono (by positivity) aux_sym_3753
    · rw [one_mul]
      induction k with
      | zero => simpa using aux_sym_3753
      | succ k ih =>
        rw [pow_succ]
        refine hmono (le_of_eq ?_) (h_step_33933 _ _ _ _ ih h_step_36124)
        push_cast
        ring
  let Φ := aux_sym_1962 p m δ K S u
  have hΦ : Monotone Φ := by
    intro a b hab
    simp only [Φ, aux_sym_1962]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · intro s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hs ⊢
      have hle : a.toNat ≤ b.toNat := Int.toNat_le_toNat hab
      have he : δ * b.toNat = δ * (b.toNat - a.toNat) + δ * a.toNat := by
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [he, pow_add, mul_assoc]
      refine hmono (le_of_eq ?_) (h_step_33933 _ _ _ _ (aux_sym_5406 _) hs)
      rw [Nat.cast_sub hle]
      ring
  have h_step_12345 : (1 : S) ∈ Φ 0 := by
    simp only [Φ, aux_sym_1962, lt_irrefl, ↓reduceIte, Submodule.mem_comap, LinearMap.mulLeft_apply]
    simpa using aux_sym_3753
  have h_step_39759 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    simp only [Φ, aux_sym_1962] at hy hz ⊢
    split_ifs at hy with ha
    · rw [(Submodule.mem_bot K).1 hy, zero_mul]
      exact zero_mem _
    split_ifs at hz with hb
    · rw [(Submodule.mem_bot K).1 hz, mul_zero]
      exact zero_mem _
    rw [if_neg (by omega)]
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hy hz ⊢
    have he : δ * (a + b).toNat = δ * a.toNat + δ * b.toNat := by
      rw [Int.toNat_add (by omega) (by omega), mul_add]
    rw [he, pow_add]
    have h := h_step_33933 _ _ _ _ hy hz
    rw [show u.coeff 0 ^ (δ * a.toNat) * u.coeff 0 ^ (δ * b.toNat) * (y * z) =
      u.coeff 0 ^ (δ * a.toNat) * y * (u.coeff 0 ^ (δ * b.toNat) * z) by ring]
    refine hmono (le_of_eq ?_) h
    rw [Int.toNat_add (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨aux_sym_1264, h_step_53388, hsub⟩ := hSub p m K S (Option ι) Φ
    (fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) hΦ h_step_12345 h_step_39759
  have hP := of_witt_lem_38 (p := p) hΦ h_step_12345 aux_sym_1264 h_step_53388
  have hY : ∀ o, AuxNs427 (p := p) Φ (fun v : aux_sym_384 (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (aux_sym_3790 p (fun _ : Option ι => m + 1) S o) :=
    fun o => aux_lem_22968 h_step_12345 (fun _ => rfl) o
  set h : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1) := (δ : WittVector p _) *
    WittVector.map (C : S →+* AuxStruct4 S fun _ : Option ι => m + 1) u₁ *
      aux_sym_3790 p (fun _ : Option ι => m + 1) S none with h_step_20419
  have hh : AuxNs427 (p := p) Φ (fun v : aux_sym_384 (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) ((Γ : ℤ) - 1) h := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [h_step_20419, Nat.cast_zero, zero_mul, zero_mul]
      exact aux_lem_15746 _
    · rw [h_step_20419, Nat.cast_one, one_mul]
      have hu₁ : AuxNs427 (p := p) Φ (fun v : aux_sym_384 (fun _ : Option ι => m + 1) =>
          (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) (-1)
          (WittVector.map (C : S →+* AuxStruct4 S fun _ : Option ι => m + 1) u₁) :=
        witt_ring_hom_lem_4 fun j hj => by
          have hcast : (-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ)))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
            push_cast
            ring
          simp only [Φ]
          rw [hcast]
          unfold aux_sym_1962
          rw [if_neg (Int.natCast_nonneg _).not_gt, Submodule.mem_comap, LinearMap.mulLeft_apply,
            Int.toNat_natCast, one_mul]
          exact hInv p m K S u u₁ hu j hj
      exact AuxNs427.mono hΦ (h_step_53388 _ _ _ _ hu₁ (hY none)) (by linarith)
  have aux_sym_8602 := hh.mono hΦ (by omega : (0 : ℤ) ≤ (Γ : ℤ) - 1)
  have hη : ∀ o, AuxNs427 (p := p) Φ (fun v : aux_sym_384 (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (aux_sym_2457 p m u₁ e δ n o) := by
    intro o
    cases o with
    | none => exact hY none
    | some l =>
      obtain ⟨c, hc, hW⟩ := hP.finset_sum_mem_lem_65 aux_sym_8602 (e l) hn
      have h_step_45035 : aux_sym_2457 p m u₁ e δ n (some l) =
          (1 + aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l) +
            ((e l : ℤ) : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) * h) *
            wittFinsetSumDef_2 p h (-e l) n - 1 := rfl
      rw [h_step_45035, wittFinsetSumDef_2, neg_neg, hW]
      set E : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1) := Int.cast (e l) with hE
      have h_step_11403 := hP.aux_lem_279 (e l)
      rw [← hE] at h_step_11403
      rw [show (1 + aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l) + E * h) *
          (1 - E * h + h ^ 2 * c) - 1 =
        aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l) * (1 - E * h + h ^ 2 * c) +
          h * h * (c - E * E + E * h * c) by ring]
      have hT := hP.add _ _ (hP.aux_sym_60 hP.one (hP.mul _ _ h_step_11403 aux_sym_8602)) (hP.mul _ _ (hP.pow aux_sym_8602 2) hc)
      have hc' := hP.add _ _ (hP.aux_sym_60 hc (hP.mul _ _ h_step_11403 h_step_11403)) (hP.mul _ _ (hP.mul _ _ h_step_11403 aux_sym_8602) hc)
      have h1 := h_step_53388 _ _ _ _ (hY (some l)) hT
      have h2 := h_step_53388 _ _ _ _ (h_step_53388 _ _ _ _ hh hh) hc'
      exact (aux_sym_1264 _ _ _ (AuxNs427.mono hΦ h1 (by linarith)) (AuxNs427.mono hΦ h2 (by linarith))).1
  have aux_sym_6589 := hsub (Option ι) (fun _ => (Γ : ℤ)) (aux_sym_2457 p m u₁ e δ n) hη J I
  have hv' : M ∈ Φ ((index p m Γ I : ℤ) - index p m Γ J) := by
    rw [finsupp_lem_67 (by omega) I, finsupp_lem_67 (by omega) J]
    exact aux_sym_6589
  have hnz : M ≠ 0 → 0 ≤ (index p m Γ I : ℤ) - index p m Γ J := by
    intro hM
    simp only [Φ, aux_sym_1962] at hv'
    split_ifs at hv' with hneg
    · exact absurd ((Submodule.mem_bot K).1 hv') hM
    · omega
  refine ⟨fun hM => by have := hnz hM; omega, fun a ha => ?_⟩
  by_cases hM : M = 0
  · rw [hM, mul_zero]
    exact zero_mem _
  have h0 := hnz hM
  have hle := hΦ (show (index p m Γ I : ℤ) - index p m Γ J ≤ (a : ℤ) by omega) hv'
  simp only [Φ, aux_sym_1962] at hle
  rw [if_neg (by omega), Submodule.mem_comap, LinearMap.mulLeft_apply, Int.toNat_natCast] at hle
  exact hle

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs5440
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs1036

variable {p : ℕ} [Fact p.Prime]

def auxDef_5219 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : aux_sym_384 fun _ : κ' => n) : aux_sym_384 fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem aux_eq_lem_12973 {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : aux_sym_87 fun _ : κ' => n) :
    aux_sym_377 p (1 : κ → ℝ) (Finsupp.mapDomain (auxDef_5219 n f) a) = aux_sym_377 p 1 a := by
  unfold aux_sym_377
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h :=
      fun (i : aux_sym_384 fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * aux_sym_3308 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem aux_mem_lem_1961 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : AuxStruct4 R fun _ : κ' => n} (hP : P ∈ submoduleDef_45 p (fun _ : κ' => n) R 1 γ) :
    rename (auxDef_5219 n f) P ∈ submoduleDef_45 p (fun _ : κ => n) R 1 γ' := by
  rw [aux_sym_6919] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [aux_eq_lem_12973]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem aux_mem_lem_1543 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ}
    {P : AuxStruct4 R fun _ : κ' => n}
    (hP : P ∈ submoduleDef_52 p (fun _ : κ' => n) R 1 γ) :
        rename (auxDef_5219 n f) P ∈ submoduleDef_52 p (fun _ : κ => n) R 1 γ := by
  rw [aux_iff_lem_1923] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [aux_eq_lem_12973]
  exact hP u (mem_support_iff.2 hu)

end AuxNs5440

open MvPolynomial

theorem aux_lem_19230 : AuxNs5440 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (AuxNs5440.auxDef_5219 n e) P,
    ⟨AuxNs5440.aux_mem_lem_1543 e hP.1, AuxNs5440.aux_mem_lem_1961 e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs2006

theorem of_witt_lem_48 (aux_sym_8186 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : AuxNs1362 p K n w c a) : AuxNs1362 p K n w c' a := fun j hj =>
  (aux_sym_8186 p K n η S w).1 (by gcongr) (ha j hj)

theorem of_witt_prime_lem_8 (aux_sym_8186 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type}
    (P : aux_sym_3711 s r φ)
    (z : AuxNs117 s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, AuxNs1362 p K n w g (z.ν l a))
    (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : AuxNs1362 p K n w g (P.aux_sym_288 z j l a) := by
  have hint := (aux_sym_8186 p K n η S w).2.2.2.2.1
  have h0 : AuxNs1362 p K n w g (0 : WittVector p S) :=
    of_witt_lem_48 aux_sym_8186 (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : AuxNs1362 p K n w g (1 : WittVector p S) :=
    of_witt_lem_48 aux_sym_8186 (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold aux_sym_3711.aux_sym_288
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end AuxNs2006

theorem aux_lem_12195 : AuxNs2006 := by
  intro aux_sym_8186 normal aux_sym_815 weight h_step_40239 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w
      𝔅 I hC hΓ hk
    h_step_16022 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x
      (P.aux_sym_900 z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ h_step_16022 hI ?_
  · have hrel : submoduleDef_112 p K (m + 1) k (fun i : Fin r × Option A =>
        i.2.elim (wittMvpolyRingHomDef p K z.x (ρ i.1))
          fun a => ∑ l, wittMvpolyRingHomDef p K z.x (pderiv l (ρ i.1)) * P.aux_sym_900 z s l a) ≤
              wittMvpolySubmoduleDef_19 p m k ρ z := by
      have h := h_step_40239 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (aux_decl_31 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold wittMvpolySubmoduleDef_19
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [aux_decl_31, wittMvpolyRingHomDef, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, aux_decl_31, aux_sym_3711.aux_sym_900, aux_sym_3711.aux_sym_288,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, aux_sym_8248 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.aux_sym_1567.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact aux_sym_815 p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.aux_sym_3760
  · intro l
    have hx : AuxNs1362 p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨AuxNs2006.of_witt_lem_48 aux_sym_8186 hle hx, fun a => ?_⟩
    have h := (aux_sym_8186 p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (AuxNs2006.of_witt_prime_lem_8 aux_sym_8186 P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show AuxNs1362 p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.aux_sym_288 z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.fld_996
    exact ⟨AuxNs2006.of_witt_lem_48 aux_sym_8186 hle h1, a', ha', AuxNs2006.of_witt_lem_48 aux_sym_8186 hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.aux_sym_9480.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end aux_sym_5167.AuxNs1036

end
