import Proofs.Matrix.MatrixFinrankSubmoduleDefs4
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.Galois.GaloisIntermediateFieldNumberField53
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Matrix.MatrixLinearMapRingHomIff3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.A
open Matrix Finset Filter Topology aux_sym_6671.AuxNs5964 aux_sym_6671.L
open E (AuxStruct297)
open aux_sym_7836 (Eqv)

variable {l n m : ℕ} [hl : Fact l.Prime]
section
variable {u u' : ℕ → aux_sym_5046 n ℤ} {g g' X : aux_sym_5046 n ℚ_[l]}
abbrev aux_sym_10578 (l : ℕ) [Fact l.Prime] (A : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℚ_[l] := A.map (Int.castRingHom _)
abbrev aux_sym_2124 (R : Type) [Field R] [CharZero R] (a : aux_sym_3583 n ℚ) : aux_sym_3583 n R := fun i => a i
theorem aux_sym_10707 {a : ℤ} {k : ℕ} (h : ((l ^ k : ℕ) : ℤ) ∣ a) : ‖(a : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa using (Padic.norm_int_le_pow_iff_dvd a k).2 (by simpa using h)
theorem aux_sym_6612 : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem aux_sym_3262 (k : ℕ) : 0 < l ^ k := pow_pos hl.out.pos k
theorem aux_sym_3795 {a b : ℕ → ℤ} {c : ℚ_[l]} (h : ∀ k, ((l ^ k : ℕ) : ℤ) ∣ a k - b k) (t : Tendsto (fun k => (a k : ℚ_[l])) atTop (𝓝 c)) :
    Tendsto (fun k => (b k : ℚ_[l])) atTop (𝓝 c) := by
  simpa using t.sub (squeeze_zero_norm (fun k => aux_sym_10707 (h k)) aux_sym_6612)
def aux_sym_9411 (u : ℕ → aux_sym_5046 n ℤ) (g : aux_sym_5046 n ℚ_[l]) : Prop := Tendsto (fun k => aux_sym_10578 l (u (l ^ k))) atTop (𝓝 g)
theorem aux_sym_9411.aux_decl_314 (t : aux_sym_9411 u g) (h : ∀ N, 0 < N → aux_sym_2711 N (u N) (u' N)) : aux_sym_9411 u' g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  aux_sym_3795 (fun k => h _ (aux_sym_3262 k) i j) (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
theorem aux_sym_9411.mul (t : aux_sym_9411 u g) (t' : aux_sym_9411 u' g') : aux_sym_9411 (fun N => u N * u' N) (g * g') := (Tendsto.mul t t').congr fun _ => Matrix.map_mul.symm
theorem aux_sym_9411.aux_sym_192 (t : aux_sym_9411 u g) {a : aux_sym_3583 n ℤ} {b : ℕ → aux_sym_3583 n ℤ} (h : ∀ k i, ((l ^ k : ℕ) : ℤ) ∣ (u (l ^ k) *ᵥ a - b k) i) :
    Tendsto (fun k => aux_sym_2124 ℚ_[l] (aux_sym_7755 (b k))) atTop (𝓝 (g *ᵥ aux_sym_2124 _ (aux_sym_7755 a))) := tendsto_pi_nhds.2 fun i =>
  (aux_sym_3795 (fun k => h k i) ((tendsto_pi_nhds.1 (((continuous_id.matrix_mulVec continuous_const).tendsto g).comp t) i).congr fun k => by
    simp [mulVec, dotProduct, aux_sym_7755, aux_sym_2124])).congr fun _ => (Rat.cast_intCast _).symm
theorem aux_sym_9411.int (t : aux_sym_9411 u g) (i j : Fin n) : ‖g i j‖ ≤ 1 :=
  le_of_tendsto' (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).norm fun _ => Padic.norm_int_le_one _
theorem aux_lem_22294 (h : AuxNs6770 u g) : aux_sym_9411 u g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (h k i j)) aux_sym_6612)
theorem aux_sym_9411.aux_decl_23 (t : aux_sym_9411 u g) {ψ : ℕ → aux_sym_5046 n ℚ} (h : ∀ k, ∃ q, l.Coprime q ∧ Eqv q (l ^ k) (ψ k) (aux_sym_7836.aux_sym_3395 (u (l ^ k)))) :
    Tendsto (fun k => (ψ k).map (Rat.castHom ℚ_[l])) atTop (𝓝 g) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
  simpa using (squeeze_zero_norm (f := fun k => (ψ k i j - u (l ^ k) i j : ℚ_[l])) (fun k => by
    obtain ⟨q, c, s, A, e⟩ := h k
    have := aux_sym_10707 (l := l) (dvd_mul_right ((l ^ k : ℕ) : ℤ) (A i j))
    replace e := congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun (congrFun e i) j)
    simp only [aux_sym_7836.aux_sym_3395, Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at e
    push_cast at e this
    rwa [← e, norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c, one_pow, one_mul] at this) aux_sym_6612).add
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
section
variable (c : ∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (u N) (u N'))
include c
theorem aux_sym_6375 {k k' : ℕ} (a : k ≤ k') (i j : Fin n) : ‖(u (l ^ k') i j - u (l ^ k) i j : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa [norm_sub_rev] using aux_sym_10707 (c _ _ (aux_sym_3262 k') (pow_dvd_pow l a) i j)
theorem aux_sym_9411.aux_decl_25 (t : aux_sym_9411 u g) : AuxNs6770 u g := fun k i j => le_of_tendsto
  ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).sub_const _).norm (eventually_atTop.2 ⟨k, fun _ a => aux_sym_6375 c a i j⟩)
theorem aux_exists_lem_558 : ∃ g : aux_sym_5046 n ℚ_[l], aux_sym_9411 u g := by
  choose g h using fun i j => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => (u (l ^ k) i j : ℚ_[l])) _
    (fun _ _ a => (dist_eq_norm' _ _).trans_le (aux_sym_6375 c a i j)) aux_sym_6612)
  exact ⟨of g, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (h i)⟩
end
theorem norm_le_lem_142 {r s : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) (h' : ∀ i j, ‖g' i j‖ ≤ s) (i j : Fin n) : ‖(g * g') i j‖ ≤ r * s :=
  have aux_sym_6612 := (norm_nonneg _).trans (h i j)
  (congrArg norm mul_apply).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg aux_sym_6612 ((norm_nonneg _).trans (h' i j))) fun c _ => (norm_mul _ _).trans_le (mul_le_mul (h i c) (h' c j) (norm_nonneg _) aux_sym_6612))
theorem aux_lem_19059 {a a' : aux_sym_5046 n ℚ_[l]} (h : aux_sym_5128 g X) (e : a * a' = 1) (i : ∀ i j, ‖a i j‖ ≤ 1) (i' : ∀ i j, ‖a' i j‖ ≤ 1) :
    aux_sym_5128 (a * g * a') (a * X * a') := by
  have s : a * g * a' - 1 = a * (g - 1) * a' := by rw [mul_sub, sub_mul, mul_one, e]
  refine ⟨fun x y => s ▸ (norm_le_lem_142 (norm_le_lem_142 i h.1) i' x y).trans_eq (by ring), ((h.2.mul_left a).mul_right a').congr_fun fun k => ?_⟩
  rw [s, mul_smul_comm, smul_mul_assoc]
  exact congrArg _ (Units.conj_pow ⟨a, a', e, mul_eq_one_comm.1 e⟩ _ _)
def aux_sym_235 {F : Type} [NormedField F] (l : ℕ) (g X : aux_sym_5046 n F) : Prop :=
  Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (𝓝 X)
theorem aux_sym_235.map {F : Type} [NormedField F] (h : aux_sym_235 l g X) {J : ℚ_[l] →+* F} (c : Continuous J) : aux_sym_235 l (g.map J) (X.map J) :=
  (((continuous_id.matrix_map c).tendsto X).comp h).congr fun k => by
    rw [← J.mapMatrix_apply, ← map_pow, ← map_one J.mapMatrix, ← map_sub]
    exact Matrix.ext fun i j => by simp
theorem aux_sym_235.int {g' X' : aux_sym_5046 m ℚ_[l]} (h : aux_sym_235 l g X) (h' : aux_sym_235 l g' X') {B : Matrix (Fin m) (Fin n) ℚ_[l]} {W : Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l])}
    (e : ∀ a ∈ W, g *ᵥ a ∈ W ∧ g' *ᵥ B *ᵥ a = B *ᵥ g *ᵥ a) {a : aux_sym_3583 n ℚ_[l]} (w : a ∈ W) : X *ᵥ a ∈ W ∧ X' *ᵥ B *ᵥ a = B *ᵥ X *ᵥ a := by
  have p : ∀ k : ℕ, g ^ k *ᵥ a ∈ W ∧ g' ^ k *ᵥ B *ᵥ a = B *ᵥ g ^ k *ᵥ a := fun k => by
    induction k with
    | zero => simpa using w
    | succ k ih => simp only [pow_succ', ← mulVec_mulVec, ih.2]; exact e _ ih.1
  have t := ((continuous_id.matrix_mulVec (continuous_const (y := a))).tendsto X).comp h
  refine ⟨W.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => ?_), tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto X').comp h')
    ((((continuous_const.matrix_mulVec continuous_id).tendsto _).comp t).congr fun k => ?_)⟩ <;>
    simp only [Function.comp, id, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, (p _).2]
  exact W.smul_mem _ (sub_mem (p _).1 w)
theorem aux_sym_235.aux_decl_178 (h : aux_sym_235 l g X) {a : aux_sym_3583 n ℚ_[l]} (e : g *ᵥ a = a) : X *ᵥ a = 0 := by
  simpa using ((show aux_sym_235 l (1 : aux_sym_5046 n ℚ_[l]) 0 by simp [aux_sym_235]).int h (B := 1) (W := LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun a e => by simpa using e) e).2
def aux_sym_251 (l : ℕ) [Fact l.Prime] (U : aux_sym_5898 n) : Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l]) := .span _ (aux_sym_2124 _ '' U)
theorem aux_sym_2810 {U : aux_sym_5898 n} {W : Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l])} (h : ∀ a, aux_sym_7755 a ∈ U → aux_sym_2124 _ (aux_sym_7755 a) ∈ W) : aux_sym_251 l U ≤ W :=
  Submodule.span_le.2 (Set.forall_mem_image.2 fun a m => by
    obtain ⟨d, A, -, d0, e, -⟩ := aux_sym_2902.aux_lt_lem_566 a a
    have := h A (e ▸ U.smul_mem _ m)
    rwa [e, show aux_sym_2124 ℚ_[l] ((d : ℚ) • a) = (d : ℚ_[l]) • aux_sym_2124 _ a from funext fun i => by simp [aux_sym_2124],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this)
theorem aux_sym_9411.aux_sym_1814 (t : aux_sym_9411 u g) {U : aux_sym_5898 n} (h : AuxNs339 u U U) : ∀ a ∈ aux_sym_251 l U, g *ᵥ a ∈ aux_sym_251 l U :=
  aux_sym_2810 (W := (aux_sym_251 l U).comap g.mulVecLin) fun a m => by
    choose b aux_sym_8407 aux_sym_6691 using fun k => h _ (aux_sym_3262 (l := l) k) a m
    exact (aux_sym_251 l U).closed_of_finiteDimensional.mem_of_tendsto (t.aux_sym_192 aux_sym_6691) (.of_forall fun k => Submodule.subset_span ⟨_, aux_sym_8407 k, rfl⟩)
theorem mem_of_ring_hom_complex_lem_11 (j : ℚ_[l] →+* ℂ) {U : aux_sym_5898 n} {a : aux_sym_3583 n ℚ_[l]} (h : a ∈ aux_sym_251 l U) : j ∘ a ∈ aux_sym_13 U := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, h, rfl⟩ := h; exact Submodule.subset_span ⟨a, h, funext fun i => (map_ratCast j _).symm⟩
  | zero => exact (funext fun _ => map_zero j : j ∘ (0 : aux_sym_3583 n ℚ_[l]) = 0) ▸ zero_mem _
  | add a b _ _ x y => exact (funext fun _ => map_add j _ _ : j ∘ (a + b) = j ∘ a + j ∘ b) ▸ add_mem x y
  | smul c a _ x => exact (funext fun _ => map_mul j _ _ : j ∘ (c • a) = j c • j ∘ a) ▸ Submodule.smul_mem _ _ x
end
omit hl in
theorem aux_decl_282 {R S : Type} [CommRing R] [CommRing S] {L : MatrixSumStruct n} (φ : R →+* S) (x : aux_sym_3583 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
omit hl in
theorem eq_of_matrix_ring_hom_lem_2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : aux_sym_3583 n R) :
    φ ∘ (A *ᵥ x) = A.map φ *ᵥ (φ ∘ x) := funext fun i => φ.map_mulVec A x i
theorem aux_sym_10603 (j : ℚ_[l] →+* ℂ) (a : aux_sym_3583 n ℚ) : j ∘ aux_sym_2124 _ a = aux_sym_2124 ℂ a := funext fun _ => map_ratCast j _

variable {D : AuxStruct54} (C : D.AuxNs171) (y : aux_sym_3583 D.n ℝ) {σ σ' : aux_sym_5908} {g g' X : aux_sym_5046 D.n ℚ_[l]} {x x' : aux_sym_3583 D.n ℚ_[l]} {k k' : AuxStruct297}
def aux_sym_7326 (σ : aux_sym_5908) (g : aux_sym_5046 D.n ℚ_[l]) : Prop := ∃ u, C.AuxNs1714 σ y y u ∧ aux_sym_9411 u g
def aux_sym_9917 (σ : aux_sym_5908) (g : aux_sym_5046 D.n ℚ_[l]) (x : aux_sym_3583 D.n ℚ_[l]) : Prop := aux_sym_7326 C y σ g ∧ aux_sym_5128 g (ad D.L _ x)
variable {C y}
theorem aux_lem_3523 {P : aux_sym_360 l} {W : aux_sym_10453 D.n ℂ} : aux_sym_284 C k y P ≤ W ↔ ∀ σ g x, aux_sym_34 k σ → aux_sym_9917 C y σ g x → P.j ∘ x ∈ W := Submodule.span_le.trans
  ⟨fun h σ g x f ⟨⟨u, m, t⟩, e⟩ => h ⟨u, g, x, ⟨σ, f, m⟩, t.aux_decl_25 (C.wf _ _ _ _ m).2.2.2.1, e, rfl⟩,
    fun h _ ⟨u, g, x, ⟨σ, f, m⟩, t, e, z⟩ => z ▸ h σ g x f ⟨⟨u, m, aux_lem_22294 t⟩, e⟩⟩
theorem aux_sym_7326.mul : aux_sym_7326 C y σ g → aux_sym_7326 C y σ' g' → aux_sym_7326 C y (σ * σ') (g * g') := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, C.mul _ _ _ _ _ _ _ m' m, t.mul t'⟩
theorem aux_sym_7326.pow (h : aux_sym_7326 C y σ g) (m : ℕ) : aux_sym_7326 C y (σ ^ (m + 1)) (g ^ (m + 1)) := by
  induction m with
  | zero => rwa [zero_add, pow_one, pow_one]
  | succ m ih => rw [pow_succ, pow_succ g]; exact ih.mul h
theorem aux_sym_7326.aux_decl_130 : aux_sym_7326 C y σ g → ∃ g', aux_sym_7326 C y σ⁻¹ g' ∧ g * g' = 1 := fun ⟨u, m, t⟩ => by
  obtain ⟨u', m', e⟩ := C.inv _ _ _ _ m
  obtain ⟨g', t'⟩ := aux_exists_lem_558 (l := l) (C.wf _ _ _ _ m').2.2.2.1
  exact ⟨g', ⟨u', m', t'⟩, mul_eq_one_comm.1 (tendsto_nhds_unique ((t'.mul t).aux_decl_314 (u' := fun _ => 1) e)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm))⟩
theorem aux_sym_7326.aux_sym_41 : aux_sym_7326 C y σ g → aux_sym_10576 D.L g := fun ⟨u, m, t⟩ x => by
  refine aux_sym_2810 (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft _ g ∘ₗ aux_sym_5248 D.L _)
    (LinearMap.mulRight _ g ∘ₗ aux_sym_5248 D.L _ ∘ₗ g.mulVecLin)) (fun a _ => ?_) (aux_sym_4674.2 fun _ => trivial)
  have e : ∀ a, aux_sym_10578 l (ad D.L ℤ a) = ad D.L _ (aux_sym_2124 ℚ_[l] (aux_sym_7755 a)) := fun a =>
    (aux_decl_282 _ a).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))
  exact tendsto_nhds_unique ((t.mul (u' := fun _ => ad D.L ℤ a) (tendsto_const_nhds.congr fun _ => (e a).symm)).aux_decl_314 fun N p =>
    ((C.wf _ _ _ _ m).2.2.2.2 N p a).1) (aux_sym_9411.mul (u := fun N => ad D.L ℤ (u N *ᵥ a))
      ((((aux_sym_5248 D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (t.aux_sym_192 fun k i => by
        rw [sub_self]; exact dvd_zero _)).congr fun k => (e _).symm) t)
theorem aux_sym_7326.aux_sym_35 (t1 : auxDef_10135) : aux_sym_7326 C y σ g → ∀ a ∈ D.aux_sym_5619 (D.aux_decl_364 y), g *ᵥ aux_sym_2124 _ a = aux_sym_2124 _ a := fun ⟨u, m, t⟩ a h =>
  aux_sym_2810 (W := LinearMap.eqLocus g.mulVecLin LinearMap.id) (fun a h => tendsto_nhds_unique (t.aux_sym_192 (b := fun _ => a) fun k i =>
    t1 D C σ y u m a (aux_iff_lem_1689.1 (aux_sym_7515 h) y (aux_lem_32166 (C.wf _ _ _ _ m).1).2.2) _ i (aux_sym_3262 k)) tendsto_const_nhds)
    (Submodule.subset_span ⟨a, h, rfl⟩)
variable (aux_sym_6360 : auxDef_13449) (P : aux_sym_360 l)
include aux_sym_6360 P
theorem aux_sym_92 {g X : aux_sym_5046 n ℚ_[l]} (h : aux_sym_5128 g X) : aux_sym_235 l g X := ((aux_sym_6360 l _ P.j).2.1 g X h).2.2
theorem deep (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (fin : auxDef_5734) (h : C.AuxStruct101 k y) : ∃ E : AuxStruct297, FiniteDimensional ℚ E ∧ k ≤ E ∧ ∀ σ, aux_sym_34 E σ →
    ∃ (g : aux_sym_5046 D.n ℚ_[l]) (x : _), aux_sym_9917 C y σ g x := by
  obtain ⟨E, _, hE⟩ := (fin D C k y h _ (aux_sym_3262 (l := l) 2)).2
  have := h.2.1
  refine ⟨k ⊔ E, inferInstance, le_sup_left, fun σ f => ?_⟩
  obtain ⟨u, m⟩ := (aux_sym_8421 D C k y h).2.1 σ fun a x => f a (le_sup_left (b := E) x)
  obtain ⟨g, t⟩ := aux_exists_lem_558 (l := l) (C.wf _ _ _ _ m).2.2.2.1
  obtain ⟨X, e⟩ := (aux_sym_6360 l _ P.j).1 g fun i j => (congrArg _ (by simp [one_apply])).trans_le ((Padic.nonarchimedean _ _).trans
    (max_le (t.aux_decl_25 (C.wf _ _ _ _ m).2.2.2.1 2 i j) (aux_sym_10707 (hE σ u (fun a x => f a (le_sup_right (a := k) x)) m i j))))
  have d := aux_sym_92 aux_sym_6360 P e
  obtain ⟨x, rfl⟩ := eq_of_matrix_lem_467 (aux_sym_122.aux_sym_4841 h.1) (δ := X) fun a => by
    have z := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := l))).smul d).add_const 1
    rw [zero_smul, zero_add] at z
    refine (mul_one _).symm.trans (tendsto_nhds_unique ((((aux_sym_5248 D.L ℚ_[l] ∘ₗ toLin'.toLinearMap.flip a
      ).continuous_of_finiteDimensional.tendsto X).comp d).mul z) (((d.mul_const _).sub (d.const_mul _)).congr fun s => ?_))
    obtain ⟨r, x⟩ := Nat.exists_eq_succ_of_ne_zero (aux_sym_3262 (l := l) s).ne'
    have := (aux_sym_7326.pow ⟨u, m, t⟩ r).aux_sym_41 a
    rw [← show l ^ s = r + 1 from x] at this
    rw [smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)), sub_add_cancel]
    change _ = ad D.L _ ((_ • _) *ᵥ a) * _
    rw [smul_mulVec, sub_mulVec, one_mulVec, aux_sym_8511, aux_sym_6328, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul (ad _ _ _),
      ← this]
    exact congrArg _ (by noncomm_ring)
  exact ⟨g, x, ⟨u, m, t⟩, e⟩
theorem aux_eq_lem_13660 (a : k ≤ k') [FiniteDimensional ℚ k'] : aux_sym_284 C k' y P = aux_sym_284 C k y P := by
  obtain ⟨_ | N, aux_sym_3759, hN⟩ := aux_lem_995 k'
  · exact aux_sym_3759.false.elim
  refine (aux_lem_3523.2 fun σ g x f => aux_lem_3523.1 le_rfl σ g x fun b m => f b (a m)).antisymm (aux_lem_3523.2 fun σ g x _ h => ?_)
  have := aux_lem_3523.1 (le_refl (aux_sym_284 C k' y P)) _ _ (((N + 1 : ℕ) : ℚ_[l]) • x) (hN σ) ⟨h.1.pow N, by
    rw [aux_sym_8511, Nat.cast_smul_eq_nsmul]; exact ((aux_sym_6360 l _ P.j).2.1 _ _ h.2).2.1 _⟩
  rwa [show P.j ∘ (((N + 1 : ℕ) : ℚ_[l]) • x) = ((N + 1 : ℕ) : ℂ) • P.j ∘ x from funext fun i => by simp,
    Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 aux_sym_3759.ne')] at this
theorem aux_lem_27836 : Lie.Sub D.L (aux_sym_284 C k y P) := fun a ha b hb => by
  rw [Lie.aux_sym_1028, aux_eq_lem_10312, neg_mem_iff]
  refine (aux_lem_3523 (W := (aux_sym_284 C k y P).comap (ad D.L ℂ b).mulVecLin)).2 (fun σ g x f h => ?_) ha
  rw [Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312, neg_mem_iff, ← aux_decl_282]
  obtain ⟨g', h', e⟩ := h.1.aux_decl_130
  have st : ∀ b ∈ aux_sym_284 C k y P, g.map P.j *ᵥ b ∈ aux_sym_284 C k y P :=
    (aux_lem_3523 (W := (aux_sym_284 C k y P).comap (g.map P.j).mulVecLin)).2 fun τ c z f' w => (eq_of_matrix_ring_hom_lem_2 P.j g z ▸ aux_lem_3523.1 le_rfl _ _ _
      ((aux_decl_371 k).mul_mem ((aux_decl_371 k).mul_mem f f') ((aux_decl_371 k).inv_mem f)) ⟨(h.1.mul w.1).mul h', h.1.aux_sym_41.aux_eq_lem_13733 e z ▸
        aux_lem_19059 w.2 e h.1.choose_spec.2.int h'.choose_spec.2.int⟩ : g.map P.j *ᵥ _ ∈ _)
  have := ((aux_sym_6360 l _ P.j).2.1 _ _ h.2).1.ge (Algebra.self_mem_adjoin_singleton _ _)
  generalize ad D.L _ x = X at this
  induction this using Algebra.adjoin_induction generalizing b with
  | mem _ z => exact z ▸ st b hb
  | algebraMap r => rw [algebraMap_eq_diagonal, diagonal_map (map_zero _)]; exact (congrArg (· ∈ aux_sym_284 C k y P)
      (funext fun i => mulVec_diagonal (fun _ => P.j r) b i)).mpr (Submodule.smul_mem _ (P.j r) hb)
  | add _ _ _ _ p q => rw [Matrix.map_add _ (map_add _), add_mulVec]; exact add_mem (p b hb) (q b hb)
  | mul _ _ _ _ p q => rw [Matrix.map_mul, ← mulVec_mulVec]; exact p _ (q b hb)

end aux_sym_6671.aux_sym_3199.A
