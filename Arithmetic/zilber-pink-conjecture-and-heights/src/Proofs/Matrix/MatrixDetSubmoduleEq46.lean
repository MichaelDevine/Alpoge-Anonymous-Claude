import Proofs.Matrix.MatrixAlgHomSubringMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs693.X
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 aux_sym_6671.L aux_sym_6671.aux_sym_9823.aux_sym_10149
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv AuxNs104 aux_sym_3395 aux_decl_38)

variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} (ρ : aux_sym_9152 D 𝔱) {p d M : ℕ} {v : aux_sym_360 p} {β δ η : aux_sym_5046 D.n ℚ}
theorem complex_eq_lem_131 (x : aux_sym_3583 D.n ℂ) : ρ.ω.map Int.cast * ad D.L ℂ x = ad D.L ℂ x * ρ.ω.map Int.cast := by
  simp only [ad, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have := congrArg (Int.castRingHom ℂ).mapMatrix (ρ.aux_sym_5619.2.1 (Pi.single j 1))
  rw [map_mul, map_mul, show ad D.L ℤ (Pi.single j 1) = D.L.c j by ext; simp [ad, Pi.single_apply]] at this
  exact this
theorem eq_of_complex_lem_31 {A : aux_sym_5046 D.n ℂ} {x : aux_sym_3583 D.n ℂ} {l : ℂ} (h : A *ᵥ x = l • x) (m : ℕ) : (A ^ m) *ᵥ x = l ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
theorem all {ι : Type} (e : Module.Basis ι ℂ (aux_sym_3583 D.n ℂ)) (A : aux_sym_5046 D.n ℂ) (W : Submodule ℂ (aux_sym_3583 D.n ℂ)) (h : ∀ j, A *ᵥ e j ∈ W) (z) :
    A *ᵥ z ∈ W := (Submodule.span_le (p := W.comap A.mulVecLin)).2 (Set.range_subset_iff.2 h) (e.mem_span z)
theorem aux_eq_lem_624 (α : aux_sym_5046 D.n ℚ) (x) : aux_sym_135 (aux_sym_8218 (α *ᵥ x)) = aux_decl_38 α *ᵥ aux_sym_135 (aux_sym_8218 x) := (congrArg aux_sym_135 (eq_of_matrix_lem_481 α x)).symm.trans (aux_eq_lem_2452 α _)
theorem complex_eq_lem_421 (t : ℚ) (x : aux_sym_5046 D.n ℚ) : aux_decl_38 (t • x) = (t : ℂ) • aux_decl_38 x := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem aux_sym_9805 {f : Fin 3 → ℂ} (h : f 1 = 1) (h' : f 0 * f 2 = 1) {a b} (n : a ≠ b) (e : f a = f b) (c) : f c ^ 2 = 1 := by
  have : f 0 = f 2 := by fin_cases a <;> fin_cases b <;> simp_all [eq_comm (a := (1 : ℂ))]
  fin_cases c <;> simp_all [pow_two]
theorem complex_of_prime_coprime_lem (hp : p.Prime) (c : d.Coprime p) (h : aux_sym_10430 D D (d * p) β) : AuxNs133 v.V.toSubring ((p : ℂ) • aux_decl_38 β) := by
  have := (complex_of_subring_lem h).smul (complex_ne_zero_of_prime_coprime_lem (v := v) hp c).2
  rwa [Nat.cast_mul, mul_smul, inv_smul_smul₀ (complex_ne_zero_of_prime_coprime_lem (v := v) hp c).1] at this
theorem complex_eq_lem_653 (hk : aux_sym_10430 D D d δ) (f : ∀ a ∈ 𝔱, δ *ᵥ a = a) : ∃ x : _ → ℂ, (∀ j, aux_decl_38 δ *ᵥ ρ.e j = x j • ρ.e j) ∧
    ∀ τ, x (τ, 1) = 1 ∧ x (τ, 0) * x (τ, 2) = 1 := by
  have o : ∀ τ, aux_decl_38 δ *ᵥ ρ.e (τ, 1) = ρ.e (τ, 1) := fun τ => (Submodule.span_le (p := LinearMap.eqLocus (aux_decl_38 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (aux_eq_lem_624 δ a).symm.trans (by rw [f a m]; rfl)) (ρ.tor τ)
  choose x hx using aux_sym_5908.complex_eq_lem_225 ρ.wt (aux_lem_11211 hk) o
  refine ⟨x, hx, fun τ => ⟨smul_left_injective ℂ (ρ.e.ne_zero _) (((hx _).symm.trans (o τ)).trans (one_smul _ _).symm), ?_⟩⟩
  obtain ⟨⟨s, c⟩, n⟩ : ∃ b, ρ.e (τ, 0) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ρ.e b ≠ 0 := by_contra fun z => ρ.e.ne_zero (τ, 0)
    (eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ fun y => by
      rw [← dotProduct_mulVec, ← ρ.e.sum_repr y]; simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
        fun b => not_not.1 (not_exists.1 z b), smul_zero, Finset.sum_const_zero]))
  have k := aux_eq_lem_8861 (L := D.L) (ρ.e (τ, 1)) (ρ.e (τ, 0)) (ρ.e (s, c))
  rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul] at k
  have k := mul_right_cancel₀ n k
  obtain ⟨rfl, rfl⟩ : τ = s ∧ c = 2 := by
    by_cases e : τ = s
    · refine ⟨e, Fin.ext (Nat.cast_injective (R := ℂ) ?_)⟩
      rw [ite_eq_left rfl, ite_eq_left e] at k
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_two, Nat.cast_ofNat] at k ⊢
      linear_combination -k
    · simp [e] at k
  have := congrArg (fun X => ρ.e (τ, 0) ⬝ᵥ X *ᵥ ρ.e (τ, 2)) ((aux_lem_11211 hk).aux_sym_9261 (aux_eq_lem_4216 hk))
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec, vecMul_transpose, hx, hx, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact mul_right_cancel₀ n (this.trans (one_mul _).symm)
theorem eq_of_complex_lem_358 {σ} {x : _ → ℂ} (h : AuxNs104 v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, aux_decl_38 δ *ᵥ ρ.e j = x j • ρ.e j) (j) :
    v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) :=
  h.2.2.2 _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (e j)
theorem ne_of_complex_lem_16 {σ} {x : _ → ℂ} (h : AuxNs104 v 𝔱 M (ρ.e (σ, 1)) δ) (e : ∀ j, aux_decl_38 δ *ᵥ ρ.e j = x j • ρ.e j) {N : ℕ} (o : 0 < N)
    {c : Fin 3} (n : c ≠ 1) : x (σ, c) ^ N ≠ 1 := fun z => by
  have := congrArg v.V.valuation z
  rw [map_pow, map_one, pow_eq_one_iff_of_nonneg zero_le o.ne', eq_of_complex_lem_358 ρ h e, ite_eq_left rfl, zpow_eq_one_iff_right₀ zero_le v.lt.ne] at this
  exact n (Fin.ext (by simp only [Fin.val_one] at this ⊢; omega))
theorem aux_lem_7743 (σ) : aux_sym_2428 𝔱 (ρ.e (σ, 1)) := ⟨Submodule.span_mono (by rintro _ ⟨a, m, rfl⟩; exact ⟨_, aux_sym_7515 m, rfl⟩) (ρ.tor σ), fun x l n e =>
  by_contra fun z => n (ρ.e.repr.injective (Finsupp.ext fun j => (aux_sym_5908.aux_eq_zero_lem_257 ρ.e (ρ.wt σ) e fun q => z
    ⟨if σ = j.1 then 1 - (j.2.1 : ℤ) else 0, q.symm.trans (by split_ifs <;> simp)⟩).trans (by simp)))⟩
theorem of_complex_lem_140 (aux_sym_1530 : D.AuxNs458 ⊤ D.y₀) {ι : Type} (g : ι → aux_sym_5046 D.n ℚ) (x : ι → _ → ℂ) (e : ∀ i j, aux_decl_38 (g i) *ᵥ ρ.e j = x i j • ρ.e j)
    (n : ∀ j, ∃ i, ∀ c, c ≠ 1 → x i (ρ.J j, c) ≠ 1) (τ) (h : ∀ i c, x i (τ, c) = 1) : False := by
  let Ω : aux_sym_5046 D.n ℂ := ρ.ω.map Int.cast - ρ.a τ • 1
  have eΩ : ∀ j, Ω *ᵥ ρ.e j = (ρ.a j.1 - ρ.a τ) • ρ.e j := fun j => by
    rw [sub_mulVec, ρ.aux_sym_5619.2.2, smul_mulVec, one_mulVec, sub_smul]
  have e' : ∀ i j, (aux_decl_38 (g i) - 1) *ᵥ ρ.e j = (x i j - 1) • ρ.e j := fun i j => by rw [sub_mulVec, e, one_mulVec, sub_smul, one_smul]
  let R := LinearMap.range Ω.mulVecLin
  let U : aux_sym_5898 D.n := (R.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)
  have c : ∀ y : aux_sym_3583 D.n ℚ, aux_sym_135 (aux_sym_8218 y) = Rat.castHom ℂ ∘ y := fun y => funext fun _ => Complex.ofReal_ratCast _
  have u : ∀ y, y ∈ U ↔ aux_sym_135 (aux_sym_8218 y) ∈ R := fun y => c y ▸ Iff.rfl
  have b : ∀ j, Pi.basisFun ℂ _ j = aux_sym_135 (aux_sym_8218 (Pi.single j 1 : aux_sym_3583 D.n ℚ)) := fun j => funext fun a => by
    simp [c, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  have s : ∀ i z, (aux_decl_38 (g i) - 1) *ᵥ z ∈ aux_sym_13 U := fun i => all (Pi.basisFun ℂ _) _ _ fun j => by
    have q : aux_decl_38 (g i - 1) = aux_decl_38 (g i) - 1 := (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (congrArg _ aux_eq_lem_8533)
    rw [b, ← q, ← aux_eq_lem_624]
    refine Submodule.subset_span ⟨_, (u _).2 ?_, rfl⟩
    rw [aux_eq_lem_624, q]
    refine all ρ.e _ _ (fun ⟨σ, a⟩ => ?_) _
    rw [e']
    by_cases o : σ = τ
    · rw [o, h, sub_self, zero_smul]; exact zero_mem _
    · exact R.smul_mem _ ((R.smul_mem_iff (sub_ne_zero.2 (ρ.aux_sym_5619.1.ne o))).1 ⟨_, eΩ (σ, a)⟩)
  have t := aux_sym_1530.2 U (fun y _ y' m => (u _).2 (by
    obtain ⟨z, f⟩ := (u _).1 m
    refine ⟨ad D.L ℂ (aux_sym_135 (aux_sym_8218 y)) *ᵥ z, ?_⟩
    rw [aux_eq_lem_624, ← f, show aux_decl_38 (ad D.L ℚ y) = _ from aux_eq_lem_10227 (Rat.castHom ℂ) y, ← c, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      mulVec_mulVec, sub_mul, mul_sub, complex_eq_lem_131, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])) (by
    rintro _ ⟨-, z, rfl⟩
    have := all ρ.e (ad D.L ℂ (Complex.I • aux_sym_135 D.y₀)) (aux_sym_13 U) (fun ⟨σ, a⟩ => by
      rw [ρ.aux_sym_1338, sum_eq_of_finset_lem_161, sum_mulVec]
      refine sum_mem fun j _ => ?_
      rw [ρ.wt]
      split_ifs with o
      · obtain ⟨i, n⟩ := n j
        obtain rfl : ρ.J j = σ := o
        by_cases q : a = 1
        · simp [q]
        · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (sub_ne_zero.2 (n a q))).1 (e' i _ ▸ s i _))
      · simp) (aux_sym_135 z)
    rw [aux_sym_8511, smul_mulVec, Submodule.smul_mem_iff _ Complex.I_ne_zero, complex_eq_lem_106, ← eq_of_matrix_lem_759] at this
    exact aux_lem_33201.2 fun φ => aux_lem_3956.1 this (φ ∘ₗ Complex.reLm.restrictScalars ℚ))
  obtain ⟨z, f⟩ := all (Pi.basisFun ℂ _) 1 R (fun j => by rw [one_mulVec, b]; exact (u _).1 (t trivial)) (ρ.e (τ, 0))
  simpa [show Ω *ᵥ z = _ from f] using aux_sym_5908.aux_sym_7358 ρ.e eΩ z (τ, 0)
theorem aux_sym_6943 {S : Set (aux_sym_5046 D.n ℚ)} (sp : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ S) {A : aux_sym_5046 D.n ℂ} {h : aux_sym_3583 D.n ℂ}
    (f : ∀ s ∈ S, A *ᵥ aux_decl_38 s *ᵥ h = aux_decl_38 s *ᵥ h) (x : aux_sym_3583 D.n ℂ) : A *ᵥ ad D.L ℂ x *ᵥ h = ad D.L ℂ x *ᵥ h := by
  have k : ∀ s ∈ Submodule.span ℚ S, A *ᵥ aux_decl_38 s *ᵥ h = aux_decl_38 s *ᵥ h := fun s m => by
    induction m using Submodule.span_induction with
    | mem x m => exact f x m
    | zero => simp
    | add x y _ _ a b => rw [show aux_decl_38 (x + y) = aux_decl_38 x + aux_decl_38 y from map_add (Rat.castHom ℂ).mapMatrix x y, add_mulVec, mulVec_add, a, b]
    | smul t x _ a => rw [complex_eq_lem_421, smul_mulVec, mulVec_smul, a]
  simp only [ad, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← aux_sym_6386, show aux_sym_3395 (D.L.c j) = ad D.L ℚ (Pi.single j 1) by simp [ad, Pi.single_apply]]
  exact k _ (sp _)
theorem aux_sym_23 (hp : p.Prime) (c : M.Coprime p) {r : ℕ} (hr : r.Prime) (b : aux_sym_10430 D D p β) (h : aux_sym_9512 D r M η)
    (m : AuxNs133 v.V.toSubring (aux_decl_38 (β * η * β⁻¹))) : aux_sym_9512 D r M (β * η * β⁻¹) := by
  obtain ⟨⟨j, h⟩, k, A, e⟩ := h
  obtain ⟨-, aux_sym_8407, -, -, ⟨B, aux_sym_6691⟩, B', aux_sym_5404⟩ := aux_iff_lem_2089.1 b
  obtain ⟨M0, Mi⟩ := complex_ne_zero_of_prime_coprime_lem (v := v) hp c
  have aux_sym_1090 : (M : ℚ) ≠ 0 := by exact_mod_cast M0
  obtain ⟨Z, z⟩ := aux_lem_4247 (v := v) hp (α := (M : ℚ)⁻¹ • (r : ℚ) ^ k • (β * η * β⁻¹ - 1)) (fun x y => by
    simpa [one_apply, apply_ite (Rat.cast : ℚ → ℂ)] using ((m.aux_sym_60 .aux_sym_62).smul (pow_mem (natCast_mem _ r) k)).smul Mi x y) 2 ⟨B * A * B', by
      rw [aux_eq_lem_7136, aux_eq_lem_7136, aux_sym_6691, aux_sym_5404, (eq_inv_smul_iff₀ aux_sym_1090).2 e.symm]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_one, aux_sym_8407]
      module⟩
  have q : Eqv r M (β * η * β⁻¹) 1 := ⟨k, Z, by rw [z, smul_inv_smul₀ aux_sym_1090]⟩
  obtain ⟨_, _, a⟩ := aux_eq_lem_11537 (aux_sym_1308 ▸ q : Eqv r M _ (aux_sym_3395 1))
  exact ⟨aux_lem_9974 hr (aux_lem_5129 (aux_lem_5129 b h) (aux_lem_33225 b)) a, q⟩
def aux_sym_10518 (v : aux_sym_360 p) (σ : Fin ρ.r) (β : aux_sym_5046 D.n ℚ) : Prop := (∃ d : ℕ, d.Coprime p ∧ aux_sym_10430 D D (d * p) β) ∧
  AuxNs133 v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * aux_decl_38 β) ∧ ¬ AuxNs133 v.V.toSubring (aux_decl_38 β)
variable (k : (aux_sym_9261 D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem aux_sym_8819 (h : aux_sym_10430 D D d β) (m : AuxNs133 v.V.toSubring (aux_decl_38 β)) : AuxNs133 v.V.toSubring (aux_decl_38 β⁻¹) :=
  aux_sym_5653 k (aux_eq_lem_1869 h ▸ AuxNs133.mul (fun i j => m j i) aux_lem_10885)
theorem aux_lem_11875 (h : aux_sym_10430 D D d β) (m : ∀ i, AuxNs133 v.V.toSubring (aux_decl_38 β⁻¹ * aux_decl_38 (ad D.L ℚ (Pi.single i 1)) * aux_decl_38 β)) : AuxNs133 v.V.toSubring (aux_decl_38 β) := by
  refine aux_eq_lem_11144 h ▸ aux_sym_8819 k (aux_lem_33225 h) (aux_sym_5653 k fun i j => ?_)
  have e := m j
  rw [show aux_decl_38 (ad D.L ℚ _) = _ from aux_eq_lem_10227 (Rat.castHom ℂ) _, ← (aux_lem_11211 (aux_lem_33225 h)).aux_eq_lem_13733 (aux_eq_lem_10626 h),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (aux_sym_9261 D.L ℂ * aux_decl_38 β⁻¹) i j = Pi.single i 1 ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ aux_decl_38 β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], trace_eq_lem_82]
  refine sum_mem fun y _ => (AuxNs133.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
open IsLocalRing in
theorem aux_sym_4293 (aux_sym_3546 : zmodPrimeDef_12) (aux_sym_10146 : finrankSubmoduleZmodDef_2) {E E' : aux_sym_5046 D.n ℂ} {t : Fin D.n ≃ Fin ρ.r × Fin 3} (i : E' * E = 1)
    (h_step_10740 : ρ.ω.map Int.cast = E * diagonal ((fun j => ρ.a j.1) ∘ t) * E') (a : AuxNs133 v.V.toSubring E) (a' : AuxNs133 v.V.toSubring E')
    (u : ∀ σ τ, (ρ.a σ - ρ.a τ)⁻¹ ∈ v.V) (hp : p.Prime) (p2 : p ≠ 2) (σ) : ∃ (S : Finset (aux_sym_3583 D.n (ZMod p))) (AuxStruct245 : aux_sym_5046 D.n ℚ → _ → Prop),
      S.card ≤ p + 1 ∧ (∀ β, aux_sym_10518 ρ v σ β → ∃ s ∈ S, AuxStruct245 β s) ∧ ∀ β β' s, AuxStruct245 β s → AuxStruct245 β' s → AuxNs133 v.V.toSubring (aux_decl_38 (β⁻¹ * β')) := by
  classical
  have am : ∀ σ, ρ.a σ ∈ v.V := fun σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (of_subring_lem_23 i a a').1 (h_step_10740 ▸ aux_sym_6386 ρ.ω ▸ aux_lem_15355 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have l := v.lt
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using aux_sym_10448 m h
  have := Fact.mk hp
  have := aux_sym_6144 (v := v) hp
  let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
  let a₀ := fun τ => (⟨_, am τ⟩ : v.V)
  let E₀ : aux_sym_5046 D.n v.V := of fun x y => ⟨_, a x y⟩
  let E₁ : aux_sym_5046 D.n v.V := of fun x y => ⟨_, a' x y⟩
  have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
  have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
  have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_step_10740.trans (by
    simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
  have aux_sym_5284 : ∀ (R : Type) [CommRing R], (aux_sym_9261 D.L R).det = (aux_sym_9261 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := finrank_submodule_eq_zero_of_det_lem ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
    (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
    (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
    ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
      have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
        nu (sub_ne_zero.2 (ρ.aux_sym_5619.1.ne n)) (u _ _) ((aux_lem_21176 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
      exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
    (aux_eq_lem_11208 ρ _) (fun z => nu (det_ne_zero_lem_7 D.mem) k (by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((aux_sym_5284 _).symm.trans z)
      rw [aux_sym_5284, e, Int.cast_mul, Int.cast_natCast]; exact aux_sym_10448 (intCast_mem _ m) l))
  obtain ⟨ln, S, s1, s2⟩ := aux_sym_10146 _ p _ W p2 aux_eq_lem_13520 aux_sym_3055 aux_sym_2416
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have aux_sym_5119 : ∀ {B B' : aux_sym_5046 D.n ℤ} {β β'} {d d' : ℕ}, aux_sym_3395 B = ((d * p : ℕ) : ℚ) • β → aux_sym_3395 B' = ((d' * p : ℕ) : ℚ) • β' →
      aux_sym_3395 (Bᵀ * aux_sym_9261 D.L ℤ * B') = (p ^ 2 : ℚ) • ((d * d' : ℕ) : ℚ) • (βᵀ * aux_sym_9261 D.L ℚ * β') := fun {B B' β β' d d'} e e' => by
    rw [aux_eq_lem_7136, aux_eq_lem_7136, show aux_sym_3395 Bᵀ = (aux_sym_3395 B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, smul_smul]
    exact congrArg₂ _ (by push_cast; ring) rfl
  refine ⟨S, fun β s => ∃ d : ℕ, d.Coprime p ∧ aux_sym_10430 D D (d * p) β ∧ ∃ B, aux_sym_3395 B = ((d * p : ℕ) : ℚ) • β ∧ aux_sym_2711 (p ^ 2) (Bᵀ * aux_sym_9261 D.L ℤ * B) 0 ∧
    ∃ u : aux_sym_3583 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u, s1, fun β ⟨⟨d, co, b⟩, e, n⟩ => ?_, ?_⟩
  · obtain ⟨-, aux_sym_8407, aux_sym_6691, -, ⟨B, eB⟩, -⟩ := aux_iff_lem_2089.1 b
    have o : Bᵀ * aux_sym_9261 D.L ℤ * B = (p : ℤ) ^ 2 • (d * d : ℤ) • aux_sym_9261 D.L ℤ := aux_lem_3805 (by
      rw [aux_sym_5119 eB eB, L.aux_sym_10576.aux_sym_9261 aux_sym_6691.1 aux_sym_8407, aux_sym_7850, aux_sym_7850]; push_cast; rfl)
    let x := fun j i => (B i j : ZMod p)
    have x0 : ∀ j j', x j ⬝ᵥ aux_sym_9261 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
      simpa [mul_apply, mulVec, dotProduct, aux_sym_9261, x, -zsmul_eq_mul] using
        congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
    have aux_sym_2158 : B.map Int.cast = (p : ℂ) • (d : ℂ) • aux_decl_38 β := (aux_sym_6386 B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp [mul_assoc, mul_left_comm])
    have aux_sym_5634 : ∀ j, x j ∈ W := fun j => aux_sym_9490 _ (funext fun y => by
      have := (aux_lem_21176 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
        have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : aux_sym_5046 D.n ℂ) =
            (p : ℂ) • (d : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * aux_decl_38 β : aux_sym_5046 D.n ℂ) := by
          rw [← mul_smul_comm, ← mul_smul_comm, ← aux_sym_2158, sub_mul, smul_mul_assoc, one_mul]
        simpa [mul_apply, a₀] using congrFun₂ this y j)) (aux_sym_10448 (e.smul (natCast_mem _ d) y j) l))
      simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
    obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
      obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
      have := mul_mem (complex_ne_zero_of_prime_coprime_lem (v := v) hp co).2 (intCast_mem _ m)
      rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * (d * aux_decl_38 β y j) by simpa [e] using congrFun₂ aux_sym_2158 y j),
        inv_mul_cancel_left₀ (complex_ne_zero_of_prime_coprime_lem (v := v) hp co).1] at this
    obtain ⟨s, m, c, e⟩ := s2 _ (aux_sym_5634 j) (x0 j j) x1
    choose c' e' using fun j' => ln _ (aux_sym_5634 j) _ (aux_sym_5634 j') x1 (x0 j j) (x0 j j') (x0 j' j')
    have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨s, m, d, co, b, B, eB, fun y y' => ⟨d * d * aux_sym_9261 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
      fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
  rintro β β' s ⟨d, co, h, B, e, b⟩ ⟨d', aux_sym_9011, -, B', e', b'⟩
  choose Z z using aux_sym_3546 _ p _ B B' s hp p2 aux_eq_lem_13520 (by rintro _ (rfl | rfl); exacts [b, b'])
  have o : aux_sym_3395 (of Z) = ((d * d' : ℕ) : ℚ) • (βᵀ * aux_sym_9261 D.L ℚ * β') := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
    simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (aux_sym_5119 e e') x y))
  refine aux_sym_5653 k ?_
  obtain ⟨d0, d1⟩ := complex_ne_zero_of_prime_coprime_lem (v := v) hp (co.mul_left aux_sym_9011)
  have := (aux_lem_15355 (S := v.V.toSubring) (of Z)).smul d1
  rwa [o, complex_eq_lem_421, Rat.cast_natCast, inv_smul_smul₀ d0, aux_eq_lem_12289, aux_eq_lem_12289, show aux_decl_38 (aux_sym_9261 D.L ℚ) = aux_sym_9261 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
    show aux_decl_38 βᵀ = (aux_decl_38 β)ᵀ from rfl, ← aux_eq_lem_1869 h, mul_assoc, ← aux_eq_lem_12289] at this

end aux_sym_6671.AuxNs693.X
