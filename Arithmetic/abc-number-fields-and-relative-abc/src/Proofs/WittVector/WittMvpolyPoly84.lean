import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.WittVector.WittMvpolyLocalization3
import Proofs.General.AuxLeLemmas155
import Proofs.WittVector.WittMvpolyPoly82
import Proofs.WittVector.WittMvpolySubmodule111
import Proofs.WittVector.WittMvpolyMatrixEq28
import Proofs.WittVector.WittMvpolySubmodule112
import Proofs.WittVector.WittMvpolySubmoduleDefs4
import Proofs.WittVector.WittMvpolySubmoduleEq64

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def AuxNs427 (Φ : ℤ → Submodule K S) (ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def aux_sym_223 (Φ : ℤ → Submodule K S) (ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs427 Φ ω γ a → AuxNs427 Φ ω γ b →
    AuxNs427 Φ ω γ (a + b) ∧ AuxNs427 Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs427 Φ ω γ a → AuxNs427 Φ ω γ' b →
    AuxNs427 Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}

private lemma aux_lem_15746 (γ : ℤ) : AuxNs427 (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma AuxNs427.mono (hΦ : Monotone Φ) (ha : AuxNs427 Φ ω γ a) (h : γ' ≤ γ) :
    AuxNs427 Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

private lemma AuxNs427.add (hC : aux_sym_223 (p := p) Φ ω) (ha : AuxNs427 Φ ω γ a) (hb : AuxNs427 Φ ω γ b) :
    AuxNs427 Φ ω γ (a + b) := (hC.1 γ a b ha hb).1

private lemma AuxNs427.aux_sym_191 (hC : aux_sym_223 (p := p) Φ ω) (ha : AuxNs427 Φ ω γ a) : AuxNs427 Φ ω γ (-a) :=
  (hC.1 γ a a ha ha).2

private lemma AuxNs427.aux_lem_367 (hC : aux_sym_223 (p := p) Φ ω) (hΦ : Monotone Φ)
    (ha : AuxNs427 Φ ω γ a) (hb : AuxNs427 Φ ω γ' b) (h : 0 ≤ γ') : AuxNs427 Φ ω γ (a * b) :=
  (hC.2 γ γ' a b ha hb).mono hΦ (by linarith)

private lemma AuxNs427.aux_lem_33212 (hC : aux_sym_223 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : AuxNs427 Φ ω γ b) : ∀ a : ℕ, AuxNs427 Φ ω γ ((1 + b) ^ a - 1)
  | 0 => by
    rw [pow_zero, sub_self]
    exact aux_lem_15746 γ
  | a + 1 => by
    have ih := AuxNs427.aux_lem_33212 hC hΦ hγ hb a
    have e : (1 + b) ^ (a + 1) - 1 = ((1 + b) ^ a - 1) + (((1 + b) ^ a - 1) * b + b) := by ring
    rw [e]
    exact ih.add hC ((ih.aux_lem_367 hC hΦ hb hγ).add hC hb)

private lemma AuxNs427.finset_sum_mem_lem_4 (hC : aux_sym_223 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : AuxNs427 Φ ω γ b) :
    ∀ n : ℕ, AuxNs427 Φ ω γ (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1)
  | 0 => by
    rw [zero_add, Finset.sum_range_one, pow_zero, sub_self]
    exact aux_lem_15746 γ
  | n + 1 => by
    have ih := AuxNs427.finset_sum_mem_lem_4 hC hΦ hγ hb n
    have e : ∑ i ∈ Finset.range (n + 1 + 1), (-b) ^ i - 1 =
        (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1) * (-b) + (-b) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, ← Finset.sum_mul, pow_zero]
      ring
    rw [e]
    exact (ih.aux_lem_367 hC hΦ (hb.aux_sym_191 hC) hγ).add hC (hb.aux_sym_191 hC)

private lemma AuxNs427.of_witt_lem_20 (hC : aux_sym_223 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) {h : WittVector p (AuxStruct4 S fun _ : κ => m + 1)} (hh : AuxNs427 Φ ω γ h) (e : ℤ)
    (n : ℕ) : AuxNs427 Φ ω γ (wittFinsetSumDef_2 p h e (n + 1) - 1) := by
  have hA := hh.aux_lem_33212 hC hΦ hγ e.toNat
  have hB := (hh.finset_sum_mem_lem_4 hC hΦ hγ n).aux_lem_33212 hC hΦ hγ (-e).toNat
  have eq : wittFinsetSumDef_2 p h e (n + 1) - 1 = ((1 + h) ^ e.toNat - 1) +
      (((1 + h) ^ e.toNat - 1) *
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1) +
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1)) := by
    rw [wittFinsetSumDef_2]
    ring
  rw [eq]
  exact hA.add hC ((hA.aux_lem_367 hC hΦ hB hγ).add hC hB)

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

end Graded

section AuxStruct121
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (aux_sym_384 fun _ : Option ι => m + 1) → ℤ}

omit [Fact p.Prime] in
private lemma aux_lem_3533 {A : Type} [CommRing A] (a W η : A) :
    a * W * (1 + η) - a = a * ((W - 1) + ((W - 1) * η + η)) := by ring

private lemma witt_lem_32 (hC : aux_sym_223 (p := p) Φ ω) (hΦ : Monotone Φ) (aux_sym_3753 : (1 : S) ∈ Φ 0)
    {Γ h_step_53729 h_step_11818 : ℤ} (hω : ∀ v, ω v = p ^ v.1.2 * (Γ - 2 * v.1.2)) (hΓ : 0 ≤ Γ) (h_step_50246 : h_step_11818 ≤ 0)
    (h_step_29239 : 0 ≤ Γ + h_step_11818) {x : aux_sym_3628 p ι S} {u₁ : WittVector p S}
    (hx : ∀ l, AuxNs427 Φ ω h_step_53729 (WittVector.map C (x l))) (hu : AuxNs427 Φ ω h_step_11818 (WittVector.map C u₁))
    (e : ι → ℤ) {δ : ℕ} (hδ : δ ≤ 1) (n : ℕ) (l : ι) :
    AuxNs427 Φ ω (h_step_53729 + (Γ + h_step_11818))
      (wittOptionDef_3 p m x u₁ e δ (n + 1) l - WittVector.map C (x l)) := by
  have hη : AuxNs427 Φ ω Γ (aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l)) := aux_lem_22968 aux_sym_3753 hω _
  have hh : AuxNs427 Φ ω (Γ + h_step_11818) ((δ : WittVector p (AuxStruct4 S fun _ : Option ι => m + 1)) *
      WittVector.map C u₁ * aux_sym_3790 p (fun _ : Option ι => m + 1) S none) := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [Nat.cast_zero, zero_mul, zero_mul]
      exact aux_lem_15746 _
    · rw [Nat.cast_one, one_mul, add_comm]
      exact hC.2 _ _ _ _ hu (aux_lem_22968 aux_sym_3753 hω _)
  have hW := hh.of_witt_lem_20 hC hΦ h_step_29239 (e l) n
  rw [wittOptionDef_3, aux_lem_3533]
  exact hC.2 _ _ _ _ (hx l) (hW.add hC ((hW.aux_lem_367 hC hΦ hη hΓ).add hC
    (hη.mono hΦ (by linarith))))

end AuxStruct121

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

private lemma witt_coeff_mem_of_option_lem (x : aux_sym_3628 p ι S) (ζ : aux_sym_3628 p ι (AuxStruct4 S fun _ : Option ι => m + 1))
    (Q : AuxNs536 K (m + 1) ι) (J : aux_sym_87 fun _ : Option ι => m + 1) :
    (ev K _ (fun l => WittVector.map C (x l) + ζ l) Q).coeff J =
      ∑ I ∈ (shift p m x Q).support,
        (shift p m x Q).coeff I * (ev K _ ζ (monomial I 1)).coeff J := by
  classical
  let φ : (AuxStruct4 S fun _ : ι => m + 1) →ₐ[S] AuxStruct4 S fun _ : Option ι => m + 1 :=
    aeval fun v => (ζ v.1.1).coeff v.1.2
  let z : aux_sym_3628 p ι (AuxStruct4 S fun _ : ι => m + 1) :=
    aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) x + aux_sym_3790 p (fun _ : ι => m + 1) S
  have hz : shift p m x Q = ev K _ z Q := rfl
  have hC : ∀ l, WittVector.map φ.toRingHom (WittVector.map C (x l)) =
      WittVector.map C (x l) := by
    intro l
    ext n
    simp [WittVector.map_coeff, φ]
  have h_step_40667 : ∀ v : aux_sym_384 fun _ : ι => m + 1,
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 = φ ((z v.1.1).coeff v.1.2) := by
    intro v
    have hj : v.1.2 < m + 1 := v.2
    have aux_sym_6778 : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom (z v.1.1)) =
        WittVector.truncate (m + 1) (WittVector.map C (x v.1.1) + ζ v.1.1) := by
      simp only [z, Pi.add_apply, map_add]
      congr 1
      · exact congrArg _ (hC v.1.1)
      · refine TruncatedWittVector.ext fun i => ?_
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
          coeff_lem_88 i.2]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        erw [aeval_X]
    have := congrArg (fun y => y.coeff ⟨v.1.2, hj⟩) aux_sym_6778
    simp only [WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact this.symm
  have hom : (aeval fun v : aux_sym_384 (fun _ : ι => m + 1) =>
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 : AuxNs536 K (m + 1) ι →ₐ[K] _) =
      (φ.restrictScalars K).comp (aeval fun v => (z v.1.1).coeff v.1.2) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aeval_X, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
    exact h_step_40667 v
  have key : ev K _ (fun l => WittVector.map C (x l) + ζ l) Q = φ (shift p m x Q) := by
    rw [hz]
    exact congrArg (fun f => f Q) hom
  rw [key]
  conv_lhs => rw [(shift p m x Q).as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [φ, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]

end Expansion

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma finsupp_lem_67 {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : aux_sym_87 fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : aux_sym_384 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private lemma aux_le_lem_70 {κ : Type} {γ : ℤ} (hγ : 2 * m ≤ γ) (I : aux_sym_87 fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight
      (fun v : aux_sym_384 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * (γ - 2 * v.1.2)) I := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  have h : (0 : ℤ) ≤ γ - 2 * v.1.2 := by omega
  rw [nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) h)

private lemma le_of_submodule_lem_38 {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

omit [Fact p.Prime] in
private lemma aux_le_lem_5268 {c j : ℕ} (hp : 0 < p) :
    (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) ≤
      (c : ℝ) * ((-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) : ℤ) : ℝ) / (p : ℝ) ^ m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have key : (c : ℝ) * (-((p : ℝ) ^ j * (-1 - 2 * (j : ℝ)))) * (p : ℝ) ^ (m + 1) -
      (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by ring
  have : 0 ≤ (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by positivity
  linarith

end Weights

theorem aux_lem_4969 : auxDef_12823 := by
  intro aux_sym_9614 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_step_10179 hu₁ h_step_16022
    J aux_sym_5952
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, -, ⟨-, a', h_step_6109, ha'⟩, hx, -⟩ := h_step_10179
  have h_step_1231 : u₁ = a' := by
    calc u₁ = u₁ * (u * a') := by rw [h_step_6109, mul_one]
      _ = (u * u₁) * a' := by ring
      _ = a' := by rw [hu₁, one_mul]
  rw [← h_step_1231] at ha'
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨hmono, aux_sym_3753, h_step_33933, -, -, -, -, -⟩ := aux_sym_9614 p K (m + 1) η S w
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set n := (θ + 1) * p ^ m with hn
  let ζ : aux_sym_3628 p ι (AuxStruct4 S fun _ : Option ι => m + 1) := fun l =>
    wittOptionDef_3 p m x u₁ e δ (n + 1) l - WittVector.map C (x l)
  have hP : wittOptionDef_2 p m Q x u₁ e δ (n + 1) =
      ev K _ (fun l => WittVector.map C (x l) + ζ l) Q := by
    have aux_sym_2202 : wittOptionDef_3 p m x u₁ e δ (n + 1) =
        fun l => WittVector.map C (x l) + ζ l := by
      funext l
      exact (add_sub_cancel _ _).symm
    rw [wittOptionDef_2, aux_sym_2202]
  rw [hP, witt_coeff_mem_of_option_lem]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases h0 : (ev K _ ζ (monomial I 1)).coeff J = 0
  · rw [h0, mul_zero]
    exact zero_mem _
  let ω : (aux_sym_384 fun _ : Option ι => m + 1) → ℤ := fun v =>
    (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  have h_step_47619 : Finsupp.weight ω J = (index p m Γ J : ℤ) := (finsupp_lem_67 (by omega) J).symm
  have hJ' : (index p m Γ J : ℤ) < θ * (p : ℤ) ^ m := by exact_mod_cast aux_sym_5952
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have h_step_7027 : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have h_step_21840 : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  obtain ⟨h_step_3641, h_step_52189, hsub₁⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ h_step_7027 h_step_21840
  have hC₁ : aux_sym_223 (p := p) Φ₁ ω := ⟨h_step_3641, h_step_52189⟩
  have h_step_33187 : ∀ s : WittVector p S, AuxNs427 Φ₁ ω 0 (WittVector.map C s) := fun s =>
    witt_ring_hom_lem_4 fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have hζ₁ : ∀ l, AuxNs427 Φ₁ ω Γ (ζ l) := fun l =>
    (witt_lem_32 hC₁ hΦ₁ h_step_7027 (fun _ => rfl) (by positivity) le_rfl (by positivity)
      (fun l => h_step_33187 _) (h_step_33187 _) e hδ1 n l).mono hΦ₁ (by simp)
  have hv₁ := hsub₁ ι (fun _ => (Γ : ℤ)) ζ hζ₁ I J
  beta_reduce at hv₁
  obtain ⟨h_step_55700, -⟩ := le_of_submodule_lem_38 hv₁ h0
  have hI := finsupp_lem_67 (p := p) (κ := ι) (by omega : 2 * m ≤ Γ) I
  rw [← hI] at h_step_55700
  have hle : (index p m Γ I : ℤ) < θ * (p : ℤ) ^ m := by linarith
  have aux_sym_8976 : (shift p m x Q).coeff I ∈ 𝔅 := h_step_16022 I (by exact_mod_cast hle)
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  let Φ₂ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else submoduleDef_114 p K (m + 1) w ((c : ℝ) * a / (p : ℝ) ^ m)
  have hΦ₂ : Monotone Φ₂ := by
    intro a b hab
    simp only [Φ₂]
    split_ifs
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · exact hmono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp0.le)
  have h_step_36008 : (1 : S) ∈ Φ₂ 0 := by simpa [Φ₂] using aux_sym_3753
  have h_step_5006 : ∀ a b, Φ₂ a * Φ₂ b ≤ Φ₂ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ₂, ha]
    by_cases hb : b < 0
    · simp [Φ₂, hb]
    have hab : ¬ a + b < 0 := by omega
    simp only [Φ₂, ha, hb, hab, ↓reduceIte]
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    have e : (c : ℝ) * ((a + b : ℤ) : ℝ) / (p : ℝ) ^ m = c * a / p ^ m + c * b / p ^ m := by
      push_cast
      ring
    rw [e]
    exact h_step_33933 _ _ y z hy hz
  obtain ⟨h_step_51248, h_step_39020, h_step_46885⟩ := hSub p m K S (Option ι) Φ₂ ω hΦ₂ h_step_36008 h_step_5006
  have hC₂ : aux_sym_223 (p := p) Φ₂ ω := ⟨h_step_51248, h_step_39020⟩
  have h_step_28271 : ∀ s : WittVector p S, AuxNs1362 p K (m + 1) w c s →
      AuxNs427 Φ₂ ω (-1) (WittVector.map C s) := fun s hs => witt_ring_hom_lem_4 fun j hj => by
    have h1 := pow_nonneg (Int.natCast_nonneg p) j
    have h2 := Int.natCast_nonneg j
    have hnn : ¬ (-((p : ℤ) ^ j * (-1 - 2 * j)) < 0) := by nlinarith
    simp only [Φ₂, hnn, ↓reduceIte]
    exact hmono (aux_le_lem_5268 hp) (hs j (by omega))
  have hζ₂ : ∀ l, AuxNs427 Φ₂ ω (-1 + ((Γ : ℤ) + -1)) (ζ l) := fun l =>
    witt_lem_32 hC₂ hΦ₂ h_step_36008 (fun _ => rfl) (by positivity) (by norm_num) (by omega)
      (fun l => h_step_28271 _ (hx l).1) (h_step_28271 _ ha') e hδ1 n l
  have hv₂ := h_step_46885 ι (fun _ => -1 + ((Γ : ℤ) + -1)) ζ hζ₂ I J
  beta_reduce at hv₂
  obtain ⟨-, h_step_53982⟩ := le_of_submodule_lem_38 hv₂ h0
  have hw₀ := aux_le_lem_70 (p := p) (κ := ι) (γ := -1 + ((Γ : ℤ) + -1)) (by omega) I
  have hA : ((Finsupp.weight ω J - Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) ≤ θ * (p : ℝ) ^ m := by
    have : Finsupp.weight ω J - Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) =>
        (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I ≤ θ * (p : ℤ) ^ m := by linarith
    exact_mod_cast this
  have hθ : c * θ ≤ (c + k + 2) ^ 5 := by
    calc c * θ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c + k + 2) ^ 2 := (sq _).symm
      _ ≤ (c + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have aux_sym_8921 : (c : ℝ) * ((Finsupp.weight ω J - Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) / (p : ℝ) ^ m ≤
      (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp0]
    calc (c : ℝ) * _ ≤ c * (θ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg c)
      _ = ((c * θ : ℕ) : ℝ) * (p : ℝ) ^ m := by push_cast; ring
      _ ≤ (((c + k + 2) ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ) hp0.le
  exact Submodule.mul_mem_mul aux_sym_8976 (hmono aux_sym_8921 h_step_53982)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

lemma AuxNs3263.coeff_le_of_witt_prime_lem (aux_sym_9614 : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : AuxNs1362 p K (m + 1) w c u) (hu₁ : AuxNs1362 p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      submoduleDef_114 p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := aux_sym_9614 p K (m + 1) η S w
  have h_step_36124 := AuxNs3263.mem_of_witt_prime_lem_2 aux_sym_9614 (m + 1) w (AuxNs3263.coeff_mem_of_witt_prime_lem_2 aux_sym_9614 m c w hu) N
  have h_step_41054 : (δ : S) ∈ submoduleDef_114 p K (m + 1) w 0 := by
    have := AuxNs3263.mem_of_witt_prime_lem_5 aux_sym_9614 (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ h_step_41054 (AuxNs3263.coeff_mem_of_witt_prime_lem_2 aux_sym_9614 m c w hu₁)
  have hrj := AuxNs3263.mem_of_witt_prime_lem_2 aux_sym_9614 (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at h_step_36124
  refine hmono ?_ (hmul _ _ _ _ h_step_36124 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem aux_lem_6319 : auxDef_8696 := by
  intro aux_sym_9614 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 h_step_10179 hu1 aux_sym_8976
    J aux_sym_5952
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, h_step_4437, hUx, -⟩ := h_step_10179
  obtain ⟨R, h_step_52766, hR⟩ := hT
  have h_step_34816 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : AuxNs1362 p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', h_step_16682⟩ := h_step_4437
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (aux_sym_9614 p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set aux_sym_6304 := wittOptionDef_2 p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with h_step_29193
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, h_step_29193]
    simp [Polynomial.eval_finset_sum, AuxNs3263.finset_sum_eq_lem_107 (Nat.succ_pos B)]
  have key := AuxNs3263.poly_ideal_mem_of_witt_lem (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ h_step_34816
  have h_step_36023 := AuxNs3263.coeff_eq_zero_lem_33 (Ideal.Quotient.eq.mp key) aux_sym_5952
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at h_step_36023
  have hL := AuxNs3263.poly_coeff_mem_of_witt_lem aux_sym_9614 (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF aux_sym_6304 J aux_sym_5952 aux_sym_8976
    (AuxNs3263.coeff_le_of_witt_prime_lem aux_sym_9614 w u u₁ h_step_4437.1 hu₁ h_step_34816)
  have hW := AuxNs3263.coeff_option_mem_of_witt_lem (b := B) (D := D) (θ := θ) h_step_34816 R h_step_52766 u u' t y J
    (lt_of_le_of_lt (AuxNs3263.aux_le_lem_4006 hΓ J) aux_sym_5952)
  rw [h_step_36023] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * aux_sym_6304.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
          (AuxNs3263.wittPrimeOptionDef_6 p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (AuxNs3263.wittPrimeOptionDef_6 p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff
              0 ^ (N * p ^ m) * aux_sym_6304.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((aux_sym_9614 p K (m + 1) _ S _).1 ?_ hW)))
        (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_27530 : auxDef_13333 := fun span sub lin =>
  aux_lem_28273 span
    (aux_lem_17758 span lin (aux_lem_10169 sub)
        (aux_lem_19735 span sub (aux_lem_31914 span sub)))
    (aux_lem_4969 span sub) (aux_lem_6319 span sub)

end aux_sym_5167.AuxNs1036
