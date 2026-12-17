import Proofs.MvPolynomial.MvpolyMatrixComplex80

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.N
open Matrix Complex Filter Topology aux_sym_6671 aux_sym_6671.N aux_sym_6671.N.MatrixDetNs5 MvPolynomial
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.AuxNs20 (aux_sym_8398 aux_sym_378 Germ mvpolyComplexAnalyticDef_3)
open aux_sym_6671.N.AuxNs1064 (mvpolySubalgebraComplexDef_4 aux_sym_283)
open aux_sym_6671.N.MatrixDetNs35 (aux_sym_260)

section
variable {A W Φ : Type} (ε : ℝ) (H : Φ → ℝ → A → W → Prop) (Res : Φ → A → W → Prop)
def AuxNs5826 (𝔊 : Set (A × W)) : Prop := ∃ C : ℝ, ∀ (f : Φ) (T : ℝ) (S : Finset A) (v : A → W), 1 ≤ T →
  (∀ p ∈ S, (p, v p) ∈ 𝔊 ∧ H f T p (v p)) → C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Res f p (v p')
variable {ε H Res}
theorem AuxNs5826.AuxNs334 {n : Type} [Fintype n] {𝔊 : n → Set (A × W)} (h : ∀ i, AuxNs5826 ε H Res (𝔊 i)) {h_step_50903 : Set (A × W)}
    (hc : ∀ p ∈ h_step_50903, ∃ i, p ∈ 𝔊 i) : AuxNs5826 ε H Res h_step_50903 := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun f X S v hX hS hcard => ?_⟩
  have a1 : S.card ≤ ∑ i, (S.filter fun p => (p, v p) ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc _ (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have a2 : ∑ i, C i * X ^ ε < ∑ i, ((S.filter fun p => (p, v p) ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast a1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt a2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i f X _ v hX (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩
end

section
variable {X σ κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {φ : X → σ → ℂ}
theorem eval_mem_of_mvpoly_complex_lem_2 (h : aux_sym_9621 𝓡 φ) (P : MvPolynomial σ ℂ) : (fun x => eval (φ x) P) ∈ 𝓡 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact 𝓡.algebraMap_mem c
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact mul_mem hp (h i)
theorem of_linear_map_complex_lem_3 [Fintype σ] (h : aux_sym_9621 𝓡 φ) (A : (σ → ℂ) →ₗ[ℂ] κ → ℂ) : aux_sym_9621 𝓡 fun x => A (φ x) := by
  classical
  simpa only [← A.pi_apply_eq_sum_univ] using h.aux_decl_322 fun i => A fun j => if i = j then 1 else 0
theorem aux_mem_lem_1990 (i : σ) : (fun x => x i) ∈ mvpolySubalgebraComplexDef_4 σ := ⟨MvPolynomial.X i, fun _ => eval_X _⟩
variable (𝓡) in
def AuxNs217 (Q : X → Prop) : Prop := ∃ (L : Type) (_ : Fintype L) (f : X → L → ℂ), aux_sym_9621 𝓡 f ∧ ∀ x, Q x ↔ ∀ l, f x l = 0
theorem AuxNs217.aux_decl_400 {Q Q' : X → Prop} (h : AuxNs217 𝓡 Q) (h' : AuxNs217 𝓡 Q') : AuxNs217 𝓡 fun x => Q x ∧ Q' x :=
  let ⟨_, _, f, a, b⟩ := h
  let ⟨_, _, f', a', b'⟩ := h'
  ⟨_, inferInstance, fun x => Sum.elim (f x) (f' x), Sum.rec a a', fun x => (and_congr (b x) (b' x)).trans
    (Sum.forall (p := fun l => Sum.elim (f x) (f' x) l = 0)).symm⟩
theorem eq_zero_of_matrix_complex_lem_30 [Fintype κ] {A : X → Matrix κ κ ℂ} (h : aux_sym_5904 𝓡 A) : AuxNs217 𝓡 fun x => A x = 0 :=
  ⟨κ × κ, inferInstance, fun x e => A x e.1 e.2, fun e => h e.1 e.2, fun x => Matrix.ext_iff.symm.trans
    (Prod.forall (p := fun e => A x e.1 e.2 = 0)).symm⟩
theorem of_complex_lem_680 {D : AuxStruct54} {v : X → aux_sym_5046 D.n ℂ} (h : aux_sym_5904 𝓡 v) (x₀ : aux_sym_3583 D.n ℝ) : AuxNs217 𝓡 fun x => D.AuxNs5301 (v x) x₀ :=
  (eq_zero_of_matrix_complex_lem_30 (((aux_sym_5904.const _).mul h).mul (aux_sym_5904.const _))).aux_decl_400 (eq_zero_of_matrix_complex_lem_30 (((aux_sym_5904.const _).mul h).mul (aux_sym_5904.const _)))
theorem of_complex_lem_37 {D : AuxStruct54} {v : X → aux_sym_5046 D.n ℂ} (h : aux_sym_5904 𝓡 v) : aux_sym_5904 𝓡 fun x => aux_sym_260 (v x) := ((aux_sym_5904.const _).mul h.aux_sym_79).mul (aux_sym_5904.const _)
end

variable {K : ℕ} {κ : Type}
def aux_sym_1421 (x : κ → ℂ) : Prop := ∀ k, x k ∈ (⊥ : Subring ℂ)
def complexDef_271 (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) : Prop := ∀ ζ, aux_sym_1421 ζ → aux_sym_1421 (A ζ)
def matrixLinearMapComplexDef_11 (A : κ → Fin K → ℤ) : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ := (Matrix.of fun k j => (A k j : ℂ)).mulVecLin
theorem eq_of_complex_lem_702 (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : matrixLinearMapComplexDef_11 A s = aux_sym_378 A s := rfl
theorem aux_lem_32522 (A : κ → Fin K → ℤ) : complexDef_271 (matrixLinearMapComplexDef_11 A) := fun ζ h k =>
  show ∑ j, (A k j : ℂ) * ζ j ∈ _ from sum_mem fun j _ => mul_mem (intCast_mem _ _) (h j)
theorem aux_lem_26364 (j : Fin K) : aux_sym_1421 (Pi.single j 1) := fun i => by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
def Box (c : ℝ) (ζ : Fin K → ℂ) : Prop := ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c

theorem complex_lem_131 (h0 : mvpolyComplexAnalyticDef_3) (δ : ℕ) {ι α : Type} (κ β : Type) [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {F : (Fin K → ℂ) → α → ℂ} {𝔉 : Set (Fin K → ℂ)} {c : ℝ} (box : ∀ ζ ∈ 𝔉, Box c ζ)
    (aux_sym_5420 : ∀ q ∈ closure (aux_sym_8398 '' 𝔉), aux_sym_9621 (subalgebraComplexAnalyticDef_2 q) F) {aux_sym_3505 : (ι → ℂ) → (Fin K → ℂ) → Prop}
    (hR : AuxNs217 (mvpolySubalgebraComplexDef_4 (ι ⊕ Fin K)) fun x => aux_sym_3505 (fun e => x (.inl e)) fun j => x (.inr j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Fin K → ℂ)) (v : (Fin K → ℂ) → ι → ℤ) (f : β → MvPolynomial α ℂ), 1 ≤ T →
      (∀ k, (f k).totalDegree ≤ δ) →
      (∀ p ∈ S, p ∈ 𝔉 ∧ (∀ k, eval (F (aux_sym_8398 p)) (f k) = 0) ∧ aux_sym_3505 (fun e => v p e) p ∧ ∀ e, |(v p e : ℝ)| ≤ T) →
      (∀ p' ∈ S, ∃ A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ, complexDef_271 A ∧ (∀ j k, ‖A (Pi.single j 1) k‖ ≤ T) ∧
        (∀ s ζ, A s = 0 → aux_sym_3505 (fun e => v p' e) ζ → aux_sym_3505 (fun e => v p' e) (ζ + s)) ∧
        ∀ p ∈ S, aux_sym_3505 (fun e => v p' e) p → ∀ k, ‖A p k‖ ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Germ (fun d ζ => (∀ k, eval (F (aux_sym_8398 ζ)) (f k) = 0) ∧ aux_sym_3505 d ζ) (v p') p := by
  classical
  obtain ⟨L, _, r, r1, r2⟩ := hR
  choose R hR using r1
  obtain rfl : aux_sym_3505 = aux_sym_9078.AuxNs20.AuxNs297 R := funext fun d => funext fun ζ => propext ((r2 (Sum.elim d ζ)).trans
    (forall_congr' fun l => Eq.congr_left (hR l _).symm))
  let J : Finset (α →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => δ)
  obtain ⟨C, hC⟩ := h0 K (Finset.univ.sup fun l => (R l).totalDegree) ι L κ J β (fun b x => ∏ k, F x k ^ b.1 k) 𝔉 c box
    (fun q hq b => Finset.analyticAt_fun_prod _ fun k _ => AnalyticAt.fun_pow (aux_sym_5420 q hq k) _) ε hε
  refine ⟨C, fun T S v f hT hf hS hA hc => ?_⟩
  have hE : ∀ ζ, (∀ k, eval (F (aux_sym_8398 ζ)) (f k) = 0) ↔ aux_sym_9078.AuxNs20.AuxNs2290 (fun (b : J) x => ∏ k, F x k ^ b.1 k)
      (fun k b => (f k).coeff b.1) ζ := fun ζ => forall_congr' fun k => by
    rw [eval_eq', Finset.sum_subset (s₂ := J) (fun b hb => Finset.mem_Iic.2 fun i =>
      ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree _ i)).trans (hf k))
      (fun b _ hb => by rw [notMem_support_iff.1 hb, zero_mul]), ← Finset.sum_coe_sort J]
  simp only [hE] at hS ⊢
  refine hC T S v _ R hT (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l)) hS
    (fun p' hp' => ?_) hc
  obtain ⟨A, a1, a2, a3, aux_sym_6438⟩ := hA p' hp'
  choose B hB using fun k j => Subring.mem_bot.1 (a1 _ (aux_lem_26364 j) k)
  obtain rfl : A = matrixLinearMapComplexDef_11 B := LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun k => by simpa [matrixLinearMapComplexDef_11] using (hB k j).symm)
  exact ⟨B, fun k j => by simpa [← hB] using a2 j k, a3, fun p hp h =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 (aux_sym_6438 p hp h)⟩

structure LinearMapSubringComplexStruct {G : ℕ} {α : Type} (θ : aux_sym_3628 G → α → ℂ) (Λ : (Fin K → ℂ) →ₗ[ℂ] aux_sym_3628 G) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (c₀ : κ → ℂ)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  int : (∀ ζ, aux_sym_1421 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ complexDef_271 A
  aux_sym_4960 : ∀ ζ, (Λ ζ).IsSymm
  inj : Set.InjOn Λ {ζ | A ζ = c₀}
  box : ∀ ζ ∈ 𝔉, A ζ = c₀ ∧ Box c ζ
  par : ∀ ζ, aux_sym_5591 (F (aux_sym_8398 ζ)) (θ (Λ ζ))
  aux_sym_5420 : ∀ q ∈ closure (aux_sym_8398 '' 𝔉), aux_sym_9621 (subalgebraComplexAnalyticDef_2 q) F
def aux_sym_2850 {G : ℕ} {α : Type} (θ : aux_sym_3628 G → α → ℂ) (𝔊 : Set (aux_sym_3628 G)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ Λ A c₀ 𝔉 c F,
  LinearMapSubringComplexStruct (K := K) (κ := κ) θ Λ A c₀ 𝔉 c F ∧ 𝔊 ⊆ Λ '' 𝔉
structure LinearMapSubalgebraComplexStruct {D : AuxStruct54} {α : Type} (θ : aux_sym_3583 D.n ℝ → α → ℂ) (x₀ : aux_sym_3583 D.n ℝ) (G : (Fin K → ℂ) → aux_sym_5046 D.n ℂ)
    (Z : (Fin K → ℂ) →ₗ[ℂ] aux_sym_3583 D.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (𝔉 : Set (Fin K → ℂ)) (c : ℝ)
    (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : x₀ ∈ D.X
  int : complexDef_271 Z ∧ complexDef_271 A
  pm : ∀ (X : Type) (𝓡 : Subalgebra ℂ (X → ℂ)) ζ, aux_sym_9621 𝓡 ζ → aux_sym_5904 𝓡 fun x => G (ζ x)
  aut : ∀ ζ, AuxNs120 D (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = D.e2 (Z s) * G ζ
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • aux_sym_135 (aux_sym_283 (G ζ) x₀)‖ ≤ c ∧ complexDef_122 D (G ζ) x₀ (aux_sym_283 (G ζ) x₀)
  loc : ∀ p ∈ 𝔉, ∀ᶠ ζ in 𝓝 p, (complexDef_122 D (G ζ) x₀ (aux_sym_283 (G p) x₀) → ζ = p) ∧ ∀ y, complexDef_122 D (G ζ) x₀ y → aux_sym_5591 (F (aux_sym_8398 ζ)) (θ y)
  aux_sym_5420 : ∀ q ∈ closure (aux_sym_8398 '' 𝔉), aux_sym_9621 (subalgebraComplexAnalyticDef_2 q) F
def AuxNs399 {D : AuxStruct54} {α : Type} (θ : aux_sym_3583 D.n ℝ → α → ℂ) (𝔊 : Set (aux_sym_3583 D.n ℝ)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ),
  ∃ x₀ G Z A 𝔉 c F, LinearMapSubalgebraComplexStruct (K := K) (κ := κ) θ x₀ G Z A 𝔉 c F ∧ 𝔊 ⊆ (fun ζ => aux_sym_283 (G ζ) x₀) '' 𝔉
end AuxNs1671.N
