import Proofs.Matrix.MatrixComplexAnalytic14
import Proofs.MvPolynomial.MvpolyMatrixFinrankMem4
import Proofs.Matrix.MatrixComplexFilter18
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Matrix.MatrixSubmoduleLinIndepEq9
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq22

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.A
open Matrix aux_sym_6671 aux_sym_6671.L
open aux_sym_9078 (aux_sym_6975)
open aux_sym_9078.aux_sym_5475 (matrixSubmoduleComplexDef_5 complexDef_221)
open aux_sym_2832.aux_sym_5475 (aux_sym_3459)
open aux_sym_6671.aux_sym_298 (aux_sym_953 MvpolySubgroupComplexStruct6 auxDef_13176)
open aux_sym_6671.aux_sym_298.aux_sym_6948 (aux_sym_2407 aux_sym_7848 aux_eq_lem_627 aux_eq_lem_2002)

section
variable {p : Type} [Fintype p] [DecidableEq p]
theorem sum_eq_of_matrix_lem_50 {R : Type} [CommRing R] (A b A' : Matrix p p R) (i k : p) : (A * b * A') i k = ∑ l, ∑ m, b l m * (A i l * A' m k) := by
  simp only [mul_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem eq_of_matrix_lem_668 {R : Type} [CommRing R] (A A' : Matrix p p R) (i l m k : p) : (A * single l m (1 : R) * A') i k = A i l * A' m k := by
  simp [sum_eq_of_matrix_lem_50, single_apply, ite_and]
theorem matrix_complex_lem_26 {ι : Type} [Fintype ι] (c : ι → ℂ) (A A' : ι → Matrix p p ℂ) (b : Matrix p p ℂ) (i k : p) :
    (∑ t, c t • (A t * b * A' t - b)) i k =
      ∑ l, ∑ m, b l m * ∑ t, c t * (A t i l * A' t m k - (1 : Matrix p p ℂ) i l * (1 : Matrix p p ℂ) m k) := by
  have e := sum_eq_of_matrix_lem_50 1 b 1 i k
  rw [mul_one, one_mul] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, sum_eq_of_matrix_lem_50, smul_eq_mul]
  simp only [e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
def aux_sym_3395 (A : Matrix p p ℤ) : Matrix p p ℚ := A.map Int.cast

theorem aux_sym_216 (E : AuxStruct54) {ι : Type} [Group ι] (Γ : Subgroup ι) (ρ : ι →* Matrix p p ℤ) (r : aux_sym_3583 E.n ℚ →ₗ[ℚ] Matrix p p ℚ)
    (K : aux_sym_3583 E.n ℝ → Matrix p p ℝ) (aux_sym_6612 : Function.Injective r) (r1 : ∀ x y, r (ad E.L ℚ x *ᵥ y) = r x * r y - r y * r x)
    (r2 : ∀ (f : ℝ →ₗ[ℚ] ℚ) y, f.mapMatrix (K y) = r (f ∘ y)) {B : Set (aux_sym_3583 E.n ℝ)} (h1 : B ⊆ E.X)
    (h2 : ∀ γ ∈ Γ, ∀ y ∈ B, ∃ y' ∈ B, K y' = aux_sym_3459 (ρ γ) * K y * aux_sym_3459 (ρ γ⁻¹))
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, i ∈ Γ) ∧ ∀ b,
      (K y - K y') * b - b * (K y - K y') = ∑ i ∈ s, c i • (aux_sym_3459 (ρ i) * b * aux_sym_3459 (ρ i⁻¹) - b)) :
    ∃ U, (∀ y ∈ B, E.aux_sym_5787 U y ∧ B ⊆ E.aux_sym_179 U y) ∧ ∀ x ∈ U, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → ι), (∀ i, γ i ∈ Γ) ∧ ∀ i l m k,
      ∑ t, c t * (ρ (γ t) i l * ρ (γ t)⁻¹ m k - ρ 1 i l * ρ 1 m k) = r x i l * ρ 1 m k - ρ 1 i l * r x m k := by
  let aux_sym_4629 : ι → Module.End ℚ (Matrix p p ℚ) := fun γ => LinearMap.mulLeftRight ℚ (aux_sym_3395 (ρ γ), aux_sym_3395 (ρ γ⁻¹))
  let T : aux_sym_3583 E.n ℚ →ₗ[ℚ] Module.End ℚ (Matrix p p ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ r
  have hT : ∀ x b, T x b = r x * b - b * r x := fun _ _ => rfl
  have hc : ∀ γ b, (aux_sym_4629 γ - 1) b = aux_sym_3395 (ρ γ) * b * aux_sym_3395 (ρ γ⁻¹) - b := fun _ _ => rfl
  have mu : ∀ A A' : Matrix p p ℤ, aux_sym_3395 (A * A') = aux_sym_3395 A * aux_sym_3395 A' := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have c1 : ∀ γ δ, aux_sym_4629 (γ * δ) = aux_sym_4629 γ * aux_sym_4629 δ := fun γ δ => LinearMap.ext fun b => by
    show aux_sym_3395 (ρ (γ * δ)) * b * aux_sym_3395 (ρ (γ * δ)⁻¹) = aux_sym_3395 (ρ γ) * (aux_sym_3395 (ρ δ) * b * aux_sym_3395 (ρ δ⁻¹)) * aux_sym_3395 (ρ γ⁻¹)
    simp only [_root_.mul_inv_rev, map_mul, mu, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => aux_sym_4629 γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, aux_sym_4629 γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ (mul_mem hγ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show aux_sym_4629 γ * aux_sym_4629 δ - 1 - (aux_sym_4629 γ - 1) - (aux_sym_4629 δ - 1) = (aux_sym_4629 γ - 1) * (aux_sym_4629 δ - 1) by noncomm_ring] at this
    exact this
  let q : Matrix p p ℚ →+* Matrix p p ℝ := (Rat.castHom ℝ).mapMatrix
  have q0 : ∀ A, aux_sym_3459 A = q (aux_sym_3395 A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  have aux_sym_1323 : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (q A * M) = A * f.mapMatrix M := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => aux_sym_2407 f (M j k) (A i j))
  have aux_sym_1492 : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (M * q A) = f.mapMatrix M * A := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => (congrArg f (mul_comm _ _)).trans
      ((aux_sym_2407 f (M i j) (A j k)).trans (mul_comm _ _)))
  have aux_sym_4257 : ∀ (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) A, f.mapMatrix (t • q A) = f t • A := fun f t A =>
    Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((aux_sym_2407 f t _).trans (mul_comm _ _))
  have aux_sym_9620 : ∀ (f : ℝ →ₗ[ℚ] ℚ) y y', r (f ∘ (y - y')) = r (f ∘ y) - r (f ∘ y') := fun f y y' =>
    (congrArg r (funext fun i => map_sub f _ _)).trans (map_sub r _ _)
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ (y - y') ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, aux_sym_8407, aux_sym_6691⟩ := h3 y hy y' hy'
    have : T (f ∘ (y - y')) = ∑ i ∈ s, f (c i) • (aux_sym_4629 i - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (aux_sym_6691 (q b))
      simp only [q0, ← map_mul, ← map_sub q, map_sub f.mapMatrix, map_sum, aux_sym_1323, aux_sym_1492, aux_sym_4257, r2] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, aux_sym_9620, e]
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (aux_sym_8407 i hi))
  refine ⟨𝒜.comap T, fun y hy => ⟨⟨h1 hy, fun x hx x' hx' => ?_, fun x hx => aux_lem_33201.2 fun f => ?_⟩,
    fun y' h => ⟨h1 h, aux_lem_33201.2 (v1 _ h _ hy)⟩⟩, fun x hx => ?_⟩
  · rw [Submodule.mem_comap, show T (ad E.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, r1]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx))
  · rw [aux_eq_lem_3564, aux_eq_lem_10312]
    obtain ⟨w, aux_sym_8407, aux_sym_6691⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨y', c2, aux_sym_10146⟩ := h2 γ hγ y hy
      refine ⟨_, v1 _ c2 y hy f, ?_⟩
      rw [aux_sym_9620, ← r2 f y', aux_sym_10146, q0, q0, aux_sym_1492, aux_sym_1323, r2]
      rfl)) : 𝒜 ≤ ((𝒜.comap T).map r).comap (LinearMap.applyₗ (r (f ∘ y)))) hx
    exact neg_mem (aux_sym_6612 (aux_sym_6691.trans ((hT x _).trans (r1 x _).symm)) ▸ aux_sym_8407)
  · obtain ⟨n, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le hx)
    choose γ g1 g2 using fun i => (t i).2
    refine ⟨n, fun i => c i, γ, g1, fun i l m k => ?_⟩
    have o : aux_sym_3395 (ρ 1) = 1 := (congrArg aux_sym_3395 (map_one ρ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one)
    have e : ∑ t, c t • (aux_sym_3395 (ρ (γ t)) * single l m 1 * aux_sym_3395 (ρ (γ t)⁻¹) - aux_sym_3395 (ρ 1) * single l m 1 * aux_sym_3395 (ρ 1)) =
        r x * single l m 1 * aux_sym_3395 (ρ 1) - aux_sym_3395 (ρ 1) * single l m 1 * r x := by
      rw [o, mul_one, mul_one, one_mul, ← hT, ← ht, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl
    have e' := congrArg (fun M => ((M i k : ℚ) : ℂ)) e
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, eq_of_matrix_lem_668, smul_eq_mul, aux_sym_3395, map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_intCast] using e'
end

theorem aux_decl_49 {D : AuxStruct54} {k : aux_sym_5898 D.n} (e : D.aux_sym_1508 k = k) (H : ℕ → Submodule ℂ (aux_sym_5046 D.n ℂ))
    (h : ∀ a ∈ k, ∀ s, ∀ b ∈ H s, aux_sym_7848 ℂ (ad D.L ℚ a) * b - b * aux_sym_7848 ℂ (ad D.L ℚ a) ∈ H (s + 1)) (m : ℕ) :
    ∀ a ∈ k, ∀ s, ∀ b ∈ H s, aux_sym_7848 ℂ (ad D.L ℚ a) * b - b * aux_sym_7848 ℂ (ad D.L ℚ a) ∈ H (s + 1 + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro a ha s b hb
    induction e.ge ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, h1, a', h2, rfl⟩ := hx
      have := sub_mem (h a h1 _ _ (ih a' h2 s b hb)) (Nat.add_right_comm _ 1 m ▸ ih a' h2 _ _ (h a h1 s b hb))
      rw [aux_eq_lem_5927, map_sub, map_mul, map_mul]
      convert this using 1
      noncomm_ring
    | zero => rw [aux_eq_zero_lem_1359, map_zero, zero_mul, mul_zero, sub_zero]; exact zero_mem _
    | add x y hx hy a a' => rw [aux_sym_5935, map_add, add_mul, mul_add, add_sub_add_comm]; exact add_mem (a (e.le hx)) (a' (e.le hy))
    | smul t x hx a => rw [aux_sym_8511, aux_eq_lem_2002, smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (a (e.le hx))

variable {g r : ℕ}
def wt : aux_sym_6975 (g + r) → ℕ := Sum.elim (Fin.addCases (fun _ => 1) fun _ => 0) (Fin.addCases (fun _ => 1) fun _ => 2)
theorem aux_sym_9208 (i : aux_sym_6975 (g + r)) : (∃ i', i = Sum.map (Fin.castAdd r) (Fin.castAdd r) i' ∧ wt i = 1) ∨
    (wt i = 0 ∧ ∀ γ : aux_sym_9078.aux_sym_5458 (g + r), aux_sym_2832.AuxNs3229 γ → ∀ l, γ.1 l i = (1 : aux_sym_9078.AuxNs196 _ ℤ) l i) ∨
      wt i = 2 ∧ ∀ γ : aux_sym_9078.aux_sym_5458 (g + r), aux_sym_2832.AuxNs3229 γ → ∀ l, γ.1 i l = (1 : aux_sym_9078.AuxNs196 _ ℤ) i l := by
  rcases i with i | i <;> induction i using Fin.addCases with
  | left i => first | exact .inl ⟨.inl i, rfl, by simp [wt]⟩ | exact .inl ⟨.inr i, rfl, by simp [wt]⟩
  | right i => first
    | exact .inr (.inl ⟨by simp [wt], fun γ h l => by simpa [aux_sym_2832.low, one_apply, Pi.single_apply] using congrFun (h i) l⟩)
    | refine .inr (.inr ⟨by simp [wt], fun γ h l => ?_⟩)
      have := congrArg (aux_sym_2832.low ℤ g i ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
      have e : aux_sym_2832.low ℤ g i ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g i)) 1 := by
        ext (k | k) <;> simp [aux_sym_2832.low, J, one_apply, Pi.single_apply, eq_comm]
      simp only [← vecMul_vecMul, vecMul_transpose, h i, e, neg_vecMul, neg_inj] at this
      simpa [one_apply, Pi.single_apply, eq_comm] using congrFun this l
theorem matrix_eq_zero_lem_21 (n : Type) {i l : aux_sym_6975 (g + r)} (h : wt l ≤ wt i) : ∃ (e : ℤ) (P Q : (aux_sym_6975 g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧
    (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧ ∀ γ : aux_sym_9078.aux_sym_5458 (g + r), aux_sym_2832.AuxNs3229 γ → ∀ δ,
      γ.1 i l = e * fromBlocks (fromBlocks (aux_sym_2832.aux_sym_8626 γ.1) 0 0 δ) 0 0 1 P Q := by
  have k : (∀ γ : aux_sym_9078.aux_sym_5458 (g + r), aux_sym_2832.AuxNs3229 γ → γ.1 i l = (1 : aux_sym_9078.AuxNs196 _ ℤ) i l) → _ := fun k => (⟨(1 : aux_sym_9078.AuxNs196 _ ℤ) i l, .inr (), .inr (),
    fun h => one_apply_ne fun e => h.ne' (congrArg wt e), fun _ => rfl, fun γ a _ => (k γ a).trans (mul_one _).symm⟩ :
    ∃ (e : ℤ) (P Q : (aux_sym_6975 g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧ (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧
      ∀ γ : aux_sym_9078.aux_sym_5458 (g + r), aux_sym_2832.AuxNs3229 γ → ∀ δ, γ.1 i l = e * fromBlocks (fromBlocks (aux_sym_2832.aux_sym_8626 γ.1) 0 0 δ) 0 0 1 P Q)
  rcases aux_sym_9208 i with ⟨i, rfl, a⟩ | a | a
  · rcases aux_sym_9208 l with ⟨l, rfl, b⟩ | b | b
    exacts [⟨1, .inl (.inl i), .inl (.inl l), by omega, fun _ => rfl, fun _ _ _ => (one_mul _).symm⟩, k (b.2 · · _), by omega]
  · rcases aux_sym_9208 l with ⟨l, rfl, b⟩ | b | b
    exacts [by omega, k (b.2 · · _), by omega]
  · exact k (a.2 · · _)

def low {n : Type} (𝔥 : Submodule ℂ (Matrix (aux_sym_6975 (g + r) ⊕ n) (aux_sym_6975 (g + r) ⊕ n) ℂ)) (s : ℕ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {b | ∃ b₁, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) ∧ fromBlocks b₁ 0 0 b ∈ 𝔥}
  zero_mem' := ⟨0, fun _ _ _ => rfl, by rw [fromBlocks_zero]; exact zero_mem _⟩
  add_mem' := fun ⟨a, h, m⟩ ⟨b, h', m'⟩ => ⟨a + b, fun i k e => by rw [Matrix.add_apply, h i k e, h' i k e, add_zero],
    by simpa only [fromBlocks_add, add_zero] using add_mem m m'⟩
  smul_mem' := fun t _ ⟨a, h, m⟩ => ⟨t • a, fun i k e => by rw [Matrix.smul_apply, h i k e, smul_zero],
    by simpa only [fromBlocks_smul, smul_zero] using 𝔥.smul_mem t m⟩
theorem aux_sym_6537 (i : aux_sym_6975 (g + r)) : wt i ≤ 2 := by rcases aux_sym_9208 i with ⟨_, -, a⟩ | a | a <;> omega
variable {B : AuxNs6218 g}
def aux_sym_3392 (b : Fin B.aux_sym_9779.n → aux_sym_9078.AuxNs196 g ℤ) (F : Type) [CommRing F] :
    aux_sym_3583 B.E.n F →ₗ[F] Matrix ((aux_sym_6975 g ⊕ Fin B.D.n) ⊕ Unit) ((aux_sym_6975 g ⊕ Fin B.D.n) ⊕ Unit) F := Fintype.linearCombination F fun i =>
  (fromBlocks (Sum.elim (fun i => fromBlocks (b i) 0 0 0) (fun i => fromBlocks 0 0 0 (B.D.L.c i)) (B.e.symm i)) 0 0 0).map Int.cast
theorem aux_eq_lem_14520 (b : Fin B.aux_sym_9779.n → aux_sym_9078.AuxNs196 g ℤ) (F : Type) [CommRing F] (x x') :
    aux_sym_3392 b F (aux_sym_2902.aux_sym_297 B.e x x') = fromBlocks (fromBlocks (aux_sym_2902.AuxNs2056.aux_sym_74 F b x) 0 0 (ad B.D.L F x')) 0 0 0 := by
  rw [aux_sym_3392, Fintype.linearCombination_apply, ← B.e.sum_comp, aux_sym_2902.AuxNs2056.aux_eq_lem_14167, ad]
  ext ((i | i) | i) ((k | k) | k) <;> simp [Matrix.sum_apply, aux_sym_2902.AuxStruct26.aux_eq_lem_9479, aux_sym_2902.AuxStruct26.aux_eq_lem_11551]

theorem complex_eq_of_mvpoly_submodule_lem (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) {L M : ℕ} (G : AuxNs4042 B r L M) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (aux_sym_953 G.aux_sym_3431 d e)} {Γ} {𝔥 : Submodule ℂ (aux_sym_298.AuxNs196 G.aux_sym_3431 ℂ)} (aux_sym_5928 : MvpolySubgroupComplexStruct6 h S Γ) (cn : IsConnected S) (lie : matrixSubmoduleComplexDef_5 𝔥)
    (aux_sym_8472 : ∀ γ ∈ Γ, complexDef_221 𝔥 (auxDef_13176 ℂ γ)) (aux_sym_7739 : ∀ b ∈ 𝔥, ∃ b₁ b₂, b = fromBlocks b₁ 0 0 b₂) :
    ∃ U : aux_sym_5898 B.E.n, (∀ p ∈ S, B.E.aux_sym_5787 U (B.aux_decl_311 (G.aux_sym_283 p.2.1)) ∧ ∀ q ∈ S, B.aux_decl_311 (G.aux_sym_283 q.2.1) ∈ B.E.aux_sym_179 U (B.aux_decl_311 (G.aux_sym_283 p.2.1))) ∧
      ∀ k : aux_sym_5898 B.D.n, B.D.aux_sym_1508 k = k → (∀ a ∈ k, aux_sym_2902.aux_sym_297 B.e 0 a ∈ U) → ∀ z ∈ aux_sym_4713 k, fromBlocks 0 0 0 (ad B.D.L ℂ (aux_sym_135 z)) ∈ 𝔥 := by
  obtain ⟨R, r1, r2, aux_sym_1252⟩ := aux_sym_4616 a x j G
  obtain ⟨b, -, aux_sym_5355⟩ := aux_sym_2902.AuxNs2056.eq_of_linear_map_lem_29 B.aux_sym_10830
  have aux_sym_7779 : ∀ p ∈ S, p.2.1 ∈ G.aux_sym_3431.X := fun p hp => (aux_sym_5928.mem p hp).2 1 (one_mem _)
  have eK : ∀ p ∈ S, aux_sym_3392 b ℝ (B.aux_decl_311 (G.aux_sym_283 p.2.1)) = (2 : ℝ)⁻¹ • R.K p.2.1 := fun p hp => by
    rw [r2, AuxNs6218.aux_decl_311, aux_eq_lem_14520, aux_sym_5355.aux_sym_822 (aux_sym_2832.aux_sym_358 (G.aux_sym_283 p.2.1).1) (aux_sym_7779 p hp).1.2]
    simp only [fromBlocks_smul, smul_zero, inv_smul_smul₀ (two_ne_zero' ℝ)]
  obtain ⟨U, u1, aux_sym_8753⟩ := aux_sym_216 B.E Γ R.ρ (aux_sym_3392 b ℚ) (aux_sym_3392 b ℝ) (B := (fun p => B.aux_decl_311 (G.aux_sym_283 p.2.1)) '' S) (fun y y' e => by
      obtain ⟨y₁, y₂, rfl⟩ := aux_sym_2902.AuxStruct26.aux_eq_lem_12433 B.e y
      obtain ⟨h_step_11537, y₂', rfl⟩ := aux_sym_2902.AuxStruct26.aux_eq_lem_12433 B.e y'
      simp only [aux_eq_lem_14520, fromBlocks_inj] at e
      rw [aux_sym_5355.aux_sym_9417 e.1.1, aux_injective_lem_139 B.D.mem e.1.2.2.2]) (fun y y' => by
      obtain ⟨y₁, y₂, rfl⟩ := aux_sym_2902.AuxStruct26.aux_eq_lem_12433 B.e y
      obtain ⟨h_step_11537, y₂', rfl⟩ := aux_sym_2902.AuxStruct26.aux_eq_lem_12433 B.e y'
      simp only [B.aux_sym_10405.1, aux_sym_2902.AuxStruct26.aux_eq_lem_9546, aux_eq_lem_14520, aux_sym_7797, aux_sym_5355.aux_sym_1028, aux_eq_lem_5927, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero,
        add_zero, mul_zero])
    (fun f y => by
      have : ∀ (t : ℝ) (n : ℤ), f (t * n) = f t * n := fun t n => by rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
      rw [aux_sym_3392, aux_sym_3392, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.ext fun l m => this _ _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (B.aux_sym_10405.2.1 _ _).2 ⟨aux_sym_5355.bij.1 (aux_sym_7779 p hp).1.2, (G.c.bij.1 _ (aux_sym_7779 p hp).2).1⟩)
    (fun γ hγ => Set.forall_mem_image.2 fun p hp => ⟨_, ⟨_, aux_sym_5928.aux_sym_940 γ hγ p hp, rfl⟩, by
      rw [eK _ (aux_sym_5928.aux_sym_940 γ hγ p hp), eK p hp, mul_smul_comm, smul_mul_assoc, ← aux_sym_1252 γ _ (aux_sym_7779 p hp)]
      rfl⟩) (Set.forall_mem_image.2 fun p hp => Set.forall_mem_image.2 fun q hq => by
      obtain ⟨s, t, aux_sym_8407, aux_sym_6691⟩ := aux_sym_298.aux_sym_1932 aux_sym_298.aux_lem_2309 aux_sym_298.aux_lem_27736 (aux_sym_298.aux_sym_110 aux_sym_298.aux_lem_2309 aux_sym_298.aux_lem_15555 aux_sym_298.aux_lem_33239 aux_sym_298.aux_lem_31398 aux_sym_298.aux_lem_8474) _ d e h S Γ aux_sym_5928 cn _ R p hp q hq
      refine ⟨s, fun i => 2⁻¹ * t i, aux_sym_8407, fun b => ?_⟩
      simp only [eK p hp, eK q hq, ← smul_sub, smul_mul_assoc, mul_smul_comm, aux_sym_6691, Finset.smul_sum, smul_smul])
  refine ⟨U, fun p hp => ⟨(u1 _ ⟨p, hp, rfl⟩).1, fun q hq => (u1 _ ⟨p, hp, rfl⟩).2 ⟨q, hq, rfl⟩⟩, fun k pf hk => ?_⟩
  have step : ∀ y ∈ k, ∀ s b₁ b₂, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) →
      (∀ a ∈ 𝔥, a * fromBlocks b₁ 0 0 b₂ - fromBlocks b₁ 0 0 b₂ * a ∈ 𝔥) →
      aux_sym_7848 ℂ (ad B.D.L ℚ y) * b₂ - b₂ * aux_sym_7848 ℂ (ad B.D.L ℚ y) ∈ low 𝔥 (s + 1) := fun y hy s b₁ b₂ lo aux_sym_10648 => by
    obtain ⟨n, c, γ, g1, g2⟩ := aux_sym_8753 _ (hk y hy)
    simp only [aux_eq_lem_14520, map_zero, r1] at g2
    refine ⟨∑ t, c t • (aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ (γ t).1.1 * b₁ * aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ (γ t)⁻¹.1.1 - b₁), fun i k e => ?_, ?_⟩
    · rw [matrix_complex_lem_26]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
      have n1 := mt (lo l m) n0
      have o : (1 : aux_sym_9078.AuxNs196 (g + r) ℂ) = aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ (1 : aux_sym_298.aux_sym_5458 G.aux_sym_3431).1.1 := (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
      have P : ∀ δ : aux_sym_298.aux_sym_5458 G.aux_sym_3431, aux_sym_2832.AuxNs3229 δ.1.1 := fun δ => aux_sym_2832.aux_sym_9218 a.l δ.1.2
      simp only [o, aux_sym_9078.aux_sym_5475.aux_sym_2041, map_apply]
      by_cases c1 : wt l < wt i
      · obtain ⟨e, _, _, d1, -, d2⟩ := matrix_eq_zero_lem_21 Unit c1.le
        simp only [d2 _ (P _) 0, d1 c1, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      by_cases c2 : wt k < wt m
      · obtain ⟨e, _, _, d1, -, d2⟩ := matrix_eq_zero_lem_21 Unit c2.le
        simp only [d2 _ (P _) 0, d1 c2, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      obtain ⟨e₁, P₁, Q₁, -, d1, d2⟩ := matrix_eq_zero_lem_21 (Fin B.D.n) (show wt l ≤ wt i by omega)
      obtain ⟨e₂, P₂, Q₂, -, d3, aux_sym_5663⟩ := matrix_eq_zero_lem_21 (Fin B.D.n) (show wt k ≤ wt m by omega)
      have := congrArg ((e₁ * e₂ : ℂ) * ·) (g2 P₁ Q₁ P₂ Q₂)
      simp only [d1, d3, Rat.cast_zero, zero_mul, mul_zero, sub_zero, Finset.mul_sum] at this
      refine (Finset.sum_congr rfl fun t _ => ?_).trans this
      rw [d2 _ (P _) (γ t).2.1.1, aux_sym_5663 _ (P _) (γ t)⁻¹.2.1.1, d2 _ (P 1) (1 : aux_sym_298.aux_sym_5458 G.aux_sym_3431).2.1.1, aux_sym_5663 _ (P 1) (1 : aux_sym_298.aux_sym_5458 G.aux_sym_3431).2.1.1]
      simp only [Int.cast_mul]
      ring
    · have : aux_sym_7848 ℂ (ad B.D.L ℚ y) * b₂ - b₂ * aux_sym_7848 ℂ (ad B.D.L ℚ y) = ∑ t, c t • (aux_sym_7426 ℂ (γ t).2.1 * b₂ * aux_sym_7426 ℂ (γ t)⁻¹.2.1 - b₂) := by
        ext i k
        rw [matrix_complex_lem_26, ← mul_one (_ * b₂), ← one_mul (b₂ * _), ← mul_assoc 1, Matrix.sub_apply, sum_eq_of_matrix_lem_50, sum_eq_of_matrix_lem_50, ← aux_eq_lem_9070]
        simp only [← Finset.sum_sub_distrib, ← mul_sub]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => congrArg _
          (g2 (.inl (.inr i)) (.inl (.inr l)) (.inl (.inr m)) (.inl (.inr k))).symm
      convert sum_mem fun t (_ : t ∈ Finset.univ) => 𝔥.smul_mem (c t) (aux_sym_8472 _ (g1 t) 𝔥 _ lie aux_sym_10648)
      have s : ∀ δ : aux_sym_298.aux_sym_5458 G.aux_sym_3431, auxDef_13176 ℂ δ (fromBlocks b₁ 0 0 b₂) = fromBlocks (aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ δ.1.1 * b₁ * aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ δ⁻¹.1.1) 0 0
          (aux_sym_7426 ℂ δ.2.1 * b₂ * aux_sym_7426 ℂ δ⁻¹.2.1) := fun δ => by
        rw [auxDef_13176, aux_eq_lem_12101, aux_eq_lem_12101, aux_sym_7797, aux_sym_7797, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, ← Int.cast_mul, ← Units.val_mul,
          ← map_mul, ← Prod.fst_mul, inv_mul_cancel, Prod.fst_one, map_one, Units.val_one, Int.cast_one, one_smul]
      simp only [this, s]
      ext (i | i) (k | k) <;> simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, sub_self, smul_zero, Finset.sum_const_zero]
  have out : ∀ b ∈ low 𝔥 5, fromBlocks 0 0 0 b ∈ 𝔥 := fun b ⟨b₁, h1, h2⟩ =>
    (Matrix.ext fun i k => h1 i k (by have := aux_sym_6537 k; omega) : b₁ = 0) ▸ h2
  have a2 : ∀ y ∈ B.D.aux_sym_1508 k, aux_sym_7848 ℂ (ad B.D.L ℚ y) ∈ low 𝔥 5 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, y', hy', rfl⟩ := hy
      rw [aux_eq_lem_5927, map_sub, map_mul, map_mul]
      refine step y hy 4 0 _ (fun _ _ _ => rfl) fun t ht => ?_
      obtain ⟨t₁, t₂, rfl⟩ := aux_sym_7739 t ht
      have := out _ (neg_mem (aux_decl_49 pf (low 𝔥) (fun y hy s b ⟨b₁, h1, h2⟩ => step y hy s b₁ b h1 fun t ht => lie t ht _ h2) 4 y' hy' 0 t₂
        ⟨t₁, fun i k e => by have := aux_sym_6537 i; omega, ht⟩))
      rwa [aux_sym_7797, aux_sym_7797, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, mul_zero, zero_mul, add_neg_cancel, add_neg_cancel,
        add_neg_cancel, ← sub_eq_add_neg, ← neg_sub]
    | zero => rw [aux_eq_zero_lem_1359, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [aux_sym_5935, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [aux_sym_8511, aux_eq_lem_2002]; exact Submodule.smul_mem _ _ ha
  refine fun z hz => out _ ?_
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    rw [show aux_sym_135 (aux_sym_8218 y) = fun i => (y i : ℂ) from funext fun _ => Complex.ofReal_ratCast _, ← aux_eq_lem_627]
    exact a2 y (pf.ge hy)
  | zero => rw [show aux_sym_135 (0 : aux_sym_3583 B.D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, aux_eq_zero_lem_1359]; exact zero_mem _
  | add a b _ _ ha hb => rw [show aux_sym_135 (a + b) = aux_sym_135 a + aux_sym_135 b from funext fun _ => Complex.ofReal_add _ _, aux_sym_5935]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show aux_sym_135 (t • a) = (t : ℂ) • aux_sym_135 a from funext fun _ => Complex.ofReal_mul _ _, aux_sym_8511]; exact Submodule.smul_mem _ _ ha
end AuxNs1671.A
