import Proofs.MvPolynomial.MvpolyMatrixDet222
import Proofs.Matrix.MatrixFinsetCardIff2
import Proofs.Matrix.MatrixDetTraceEq43
import Proofs.Matrix.MatrixSubmoduleLinearMapEq39

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399.aux_sym_4628
open Matrix Complex aux_sym_6671 AuxNs1671 aux_sym_2281.B aux_sym_2832.AuxNs5361 aux_sym_2832.LT.AuxNs4376
open aux_sym_9078 (aux_sym_3628 AuxNs196 Lie aux_sym_6975 aux_sym_822 aux_sym_5808)
open aux_sym_2832 (aux_sym_10858 aux_sym_5776 aux_sym_2836 aux_sym_267 toC aux_sym_13)
open aux_sym_3620 (E Le)
open aux_sym_4729.B (aux_lem_19297 aux_lem_17697 aux_lem_31587 aux_sym_10258)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ}

theorem aux_lem_8145 (h4 : aux_sym_2832.auxDef_11251) {T : aux_sym_3628 (g' + 0)} (h : T ∈ aux_sym_10858 g' 0) : aux_sym_2832.aux_sym_8744 T = aux_sym_267 (aux_sym_822 T) := by
  have e : ∀ p : aux_sym_6975 g', (aux_sym_2832.aux_sym_7858 g' 0).symm p = .inl p := fun p => (aux_sym_2832.aux_sym_7858 g' 0).symm_apply_eq.2 (by rcases p with p | p <;> rfl)
  rw [(h4 _ _ T h).2.2.1]
  ext p q
  change fromBlocks _ _ _ _ ((aux_sym_2832.aux_sym_7858 g' 0).symm p) ((aux_sym_2832.aux_sym_7858 g' 0).symm q) = _
  rw [e, e]
  rfl
theorem aux_sym_713 {ι : Type} {b : ℕ} {f : ι → ℚ} (h : ∀ i, aux_sym_4729.aux_sym_4554 b (f i)) :
    ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = b.factorial * f i ∧ |k i| ≤ (b.factorial * b : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)
theorem aux_lem_25816 (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) {b : ℕ} {q : ℚ} (h : aux_sym_4729.aux_sym_1701 b q) : aux_sym_4729.aux_sym_4554 b q := by
  obtain ⟨P, a, b', c, e⟩ := h
  obtain ⟨u, v⟩ := (aux_sym_1298 b q ⟨P, a, b', c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  rw [Int.abs_eq_natAbs] at v
  exact ⟨Nat.cast_le.1 v, u⟩
variable {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲) (c : aux_sym_2281.aux_sym_280 B.D.L B.D.y₀ (g' + 0) m)
def aux_sym_10007 : Fin n ⊕ Fin m → AuxNs196 ((g + g') + (r + 0)) ℚ :=
  Sum.elim (fun i => aux_sym_5776 (e.ρ (Pi.single i 1)) (∑ k, e.α k i • c.ρ k)) fun k => aux_sym_5776 0 (c.z k)
def aux_sym_4184 (R : Type) [Field R] (x : aux_sym_3583 n R) (w : aux_sym_3583 m R) : AuxNs196 ((g + g') + (r + 0)) R :=
  aux_sym_5776 (∑ i, x i • (e.ρ (Pi.single i 1)).map (Rat.cast : ℚ → R)) (aux_sym_3178 R c (e.α.map (Rat.cast : ℚ → R) *ᵥ x) + aux_sym_10856 R c w)
theorem aux_lem_2620 (R : Type) [Field R] [CharZero R] (v : Fin n ⊕ Fin m → R) :
    ∑ a, v a • (aux_sym_10007 e c a).map (Rat.cast : ℚ → R) = aux_sym_4184 e c R (v ∘ .inl) (v ∘ .inr) := aux_eq_lem_4159 fun p q => by
  simp only [aux_sym_4184, Matrix.sum_apply, Matrix.smul_apply, map_apply, Fintype.sum_sum_type, aux_sym_10007, Sum.elim_inl, Sum.elim_inr, aux_sym_6658]
  rcases p with p | p <;> rcases q with q | q <;>
    simp [aux_eq_lem_11820, sum_eq_lem_212, Matrix.sum_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem aux_eq_lem_9222 (x : aux_sym_3583 n ℚ) (w : aux_sym_3583 m ℚ) : aux_sym_4184 e c ℚ x w = aux_sym_5776 (e.ρ x) (aux_sym_3178 ℚ c (e.α *ᵥ x) + aux_sym_10856 ℚ c w) := by
  refine congrArg (aux_sym_5776 · _) ?_
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul e.ρ _ _).symm
theorem submodule_iff_lem_4 {A} : A ∈ Submodule.span ℚ (Set.range (aux_sym_10007 e c)) ↔ ∃ x w, A = aux_sym_5776 (e.ρ x) (aux_sym_3178 ℚ c (e.α *ᵥ x) + aux_sym_10856 ℚ c w) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans ((aux_lem_2620 e c ℚ v).trans (aux_eq_lem_9222 e c _ _))⟩,
    fun ⟨x, w, h⟩ => ⟨Sum.elim x w, ((aux_lem_2620 e c ℚ (Sum.elim x w)).trans (aux_eq_lem_9222 e c x w)).trans h.symm⟩⟩
def aux_sym_260 : Lie ((g + g') + (r + 0)) := { Submodule.span ℚ (Set.range (aux_sym_10007 e c)) with
  lie_mem' := fun {A A'} h h' => by
    obtain ⟨x, w, rfl⟩ := (submodule_iff_lem_4 e c).1 h
    obtain ⟨x', w', rfl⟩ := (submodule_iff_lem_4 e c).1 h'
    refine (submodule_iff_lem_4 e c).2 ⟨ad D.L ℚ x *ᵥ x', 0, ?_⟩
    rw [Ring.lie_def, aux_eq_lem_10236, aux_eq_lem_10236, aux_eq_lem_1984, aux_eq_lem_2687, map_zero, add_zero (aux_sym_3178 ℚ c _), (e.aux_sym_1028 x).2.2, mulVec_mulVec, mulVec_mulVec,
      (e.aux_sym_1028 x).2.1] }
theorem complex_iff_lem_61 {A} : A ∈ aux_sym_13 (aux_sym_260 e c) ↔ ∃ x w, A = aux_sym_4184 e c ℂ x w := by
  have : aux_sym_13 (aux_sym_260 e c) = Submodule.span ℂ (Set.range fun a => toC (aux_sym_10007 e c a)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨A, h, rfl⟩
      obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun a => v a, Matrix.ext fun p q => ?_⟩
      simp only [toC, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, Submodule.subset_span (s := Set.range (aux_sym_10007 e c)) ⟨a, rfl⟩, rfl⟩
  rw [this, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans (aux_lem_2620 e c ℂ v)⟩, fun ⟨x, w, h⟩ => ⟨Sum.elim x w, (aux_lem_2620 e c ℂ _).trans h.symm⟩⟩
theorem aux_sym_187 (aux_sym_3490 : aux_sym_9078.aux_sym_1764) : ∀ A ∈ aux_sym_260 e c, aux_sym_2832.auxDef_2505 A := fun A h => by
  obtain ⟨x, w, rfl⟩ := (submodule_iff_lem_4 e c).1 h
  obtain ⟨a, t, b⟩ := (e.aux_sym_1028 x).1
  exact ⟨aux_iff_lem_429.2 ⟨a, aux_lem_26047 c aux_sym_3490 _ ((aux_iff_lem_1141 c _).2 ⟨_, _, rfl⟩)⟩, t, (aux_iff_lem_94 t).2 ⟨b, fun j => j.elim0⟩⟩
theorem aux_decl_53 (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) {R : ℕ} (s : aux_sym_4141 e R) (z : aux_sym_4729.auxDef_11244 c R) : aux_sym_2832.aux_sym_1601 (aux_sym_260 e c) (E 2 R) := by
  have b : aux_sym_3620.aux_sym_6058 R := s.2.2.1.1.1
  have p : 65536 ≤ R := b
  have l : R ≤ (R * R + R * R) ^ R := (show R ≤ R * R + R * R by nlinarith).trans (Nat.le_self_pow (by omega) _)
  have h0 : aux_sym_4729.aux_sym_4554 ((R * R + R * R) ^ R) 0 := ⟨Nat.zero_le _, le_trans (show 1 ≤ R by omega) l⟩
  have h : ∀ a u, aux_sym_4729.aux_sym_4554 ((R * R + R * R) ^ R) (aux_sym_10007 e c a (Prod.fst u) u.2) := fun a ⟨u, v⟩ => by
    obtain ⟨u, rfl⟩ := (auxDef_13620 g r g' 0).surjective u
    obtain ⟨v, rfl⟩ := (auxDef_13620 g r g' 0).surjective v
    rcases a with i | k <;> simp only [aux_sym_10007, Sum.elim_inl, Sum.elim_inr, aux_sym_6658] <;> rcases u with u | u <;> rcases v with v | v
    exacts [aux_lem_31587 (aux_lem_25816 aux_sym_1298 (s.2.2.2.2.1 i u v)) l, h0, h0, by
      rw [fromBlocks_apply₂₂, Matrix.sum_apply]
      exact aux_lem_31587 (aux_lem_17697 _ fun k => aux_lem_19297 (aux_lem_25816 aux_sym_1298 (s.2.2.2.1 k i)) (z.2.2.1 k u v))
        (Nat.pow_le_pow_right (by nlinarith) (by simpa using s.2.2.1.1.2.1.1)), h0, h0, h0, aux_lem_31587 (z.2.2.2 k u v) l]
  have A : ∀ {j}, Le j R R := Le.aux_decl_256 le_rfl
  have N := aux_sym_3620.up (k := 2) (aux_sym_3620.aux_sym_10407 b (Le.mul (Le.aux_lem_357 (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A))
    (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A)))
  generalize (R * R + R * R) ^ R = b at h N
  refine ⟨1, fun _ => one_mulVec _, Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, hk⟩ := aux_sym_713 (h a)
  have f : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.factorial_ne_zero
  rw [← inv_smul_smul₀ f (aux_sym_10007 e c a)]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(aux_sym_260 e c).smul_mem _ (Submodule.subset_span (s := Set.range (aux_sym_10007 e c)) ⟨a, rfl⟩),
    of fun u v => k (u, v), fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 N), ?_⟩)
  have o : aux_sym_9078.aux_sym_345 (1 : aux_sym_9078.aux_sym_5458 ((g + g') + (r + 0))).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1
theorem complex_eq_lem_415 (x : aux_sym_3583 B.D.n ℝ) : aux_sym_267 (c.aux_sym_180 x) = aux_sym_3178 ℂ c ((2 : ℂ) • aux_sym_135 x) + aux_sym_10856 ℂ c fun k => c.t k := Matrix.ext fun p q => by
  simp [aux_eq_lem_5116, aux_sym_267, aux_sym_135, aux_eq_lem_11820, sum_eq_lem_212, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
variable {c} (h4 : aux_sym_2832.auxDef_11251) {τ : aux_sym_3583 B.D.n ℝ → aux_sym_3628 (g' + 0)} (aux_sym_4565 : aux_sym_10258 c τ)
include h4 aux_sym_4565
theorem aux_decl_354 {μ : aux_sym_3583 n ℂ} (h : μ ∈ AuxNs1671.aux_sym_94 D μ₀) : aux_sym_2836 (e.σ μ).1 (τ (e.σ μ).2) ∈ aux_sym_10858 (g + g') (r + 0) ∧
    aux_sym_2832.aux_sym_8744 (aux_sym_2836 (e.σ μ).1 (τ (e.σ μ).2)) = aux_sym_4184 e c ℂ ((2 * I) • μ) fun k => c.t k := by
  obtain ⟨a1, a2, a3⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_4565 _ a1.2
  have t : τ (e.σ μ).2 ∈ aux_sym_10858 g' 0 := ⟨aux_sym_8407.1.1, aux_sym_8407.1⟩
  have u := (aux_iff_lem_1123 _ _).2 ⟨a1.1, t⟩
  refine ⟨u, ?_⟩
  rw [aux_eq_lem_13227 h4 _ _ u, aux_lem_8145 h4 t, aux_sym_6691, complex_eq_lem_415, a2, a3, aux_sym_4184, mulVec_smul, smul_smul, Finset.smul_sum]
  exact congrArg (aux_sym_5776 · _) (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)
theorem aux_decl_257 (l1 : aux_sym_9078.AuxNs382) (aux_sym_8060 : aux_sym_2281.auxDef_2992) {Y : aux_sym_3628 ((g + g') + (r + 0))} (h : Y ∈ aux_sym_10858 (g + g') (r + 0)) {μ : aux_sym_3583 n ℂ} {w : aux_sym_3583 m ℂ}
    (u : aux_sym_2832.aux_sym_8744 Y = aux_sym_4184 e c ℂ ((2 * I) • μ) w) : μ ∈ AuxNs1671.aux_sym_94 D μ₀ ∧ aux_sym_2836 (e.σ μ).1 (τ (e.σ μ).2) = Y := by
  obtain ⟨s, T, rfl⟩ := aux_sym_7739 h4 h u
  obtain ⟨a1, a2⟩ := (aux_iff_lem_1123 _ _).1 h
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_10105 ((aux_eq_lem_13227 h4 _ _ h).symm.trans u)
  have t : T ∈ aux_sym_5808 (g' + 0) := a2.2
  rw [aux_lem_8145 h4 a2] at aux_sym_6691
  generalize hy : e.α.map (Rat.cast : ℚ → ℂ) *ᵥ (2 * I) • μ = y at aux_sym_6691
  obtain ⟨x, x1, -, aux_sym_9368⟩ := aux_sym_8060 _ _ _ _ _ c B.D.mem T ⟨t, aux_sym_822 T, (aux_lem_33201 c _).2 ⟨fun i => (y i).re, fun i => (w i).re,
    Matrix.ext fun p q => by simpa [aux_sym_267, aux_eq_lem_11820, sum_eq_lem_212, Matrix.sum_apply] using congrArg re (congrFun₂ aux_sym_6691 p q)⟩,
    (((l1 _).1 T t).2.2.2.2 _).2 rfl⟩
  rw [aux_sym_9368, complex_eq_lem_415] at aux_sym_6691
  have c1 := aux_eq_lem_14169 c B.D.mem (aux_lem_13279 c _) (aux_lem_13279 c _) aux_sym_6691
  rw [← hy, mulVec_smul, ← smul_smul] at c1
  obtain ⟨d1, d2⟩ := (e.pt μ (s, x)).2 ⟨⟨a1, x1⟩, smul_right_injective _ two_ne_zero c1, aux_sym_8407.trans (by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm)⟩
  rw [← d2]
  exact ⟨d1, congrArg (aux_sym_2836 s) ((l1 _).2.1 (aux_sym_4565 x x1).1.1 t ((aux_sym_4565 x x1).2.trans aux_sym_9368.symm))⟩
omit h4 aux_sym_4565

theorem aux_lem_10995 (l1 : aux_sym_9078.AuxNs382) (aux_sym_3490 : aux_sym_9078.aux_sym_1764) (h4 : aux_sym_2832.auxDef_11251) (aux_sym_8060 : aux_sym_2281.auxDef_2992) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) : aux_decl_241 := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s z aux_sym_4565 _ _ _ _
  have f := fun μ => aux_decl_354 (g' := g') (c := c) (μ := μ) e h4 aux_sym_4565
  have k := fun μ h => (complex_iff_lem_61 (g' := g') e c).2 ⟨_, _, (f μ h).2⟩
  have o := mem_connectedComponentIn h₀
  refine ⟨aux_sym_260 (g' := g') e c, ⟨(f _ o).1, aux_sym_187 e _ aux_sym_3490, k _ o⟩, aux_decl_53 e _ aux_sym_1298 s z, Set.ext fun Y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, w, u⟩ := (complex_iff_lem_61 e _).1 ((Submodule.sub_mem_iff_left _ (k _ o)).1 h.2)
    rw [← smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero) x] at u
    exact ⟨_, aux_decl_257 (g' := g') (c := c) e h4 aux_sym_4565 l1 aux_sym_8060 h.1 u⟩
  · rintro ⟨μ, h, rfl⟩
    exact ⟨(f μ h).1, sub_mem (k μ h) (k _ o)⟩
end AuxNs5875.AuxNs399.aux_sym_4628
