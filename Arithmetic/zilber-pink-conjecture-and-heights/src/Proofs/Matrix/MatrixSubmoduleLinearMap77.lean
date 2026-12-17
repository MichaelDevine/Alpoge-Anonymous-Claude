import Proofs.Matrix.MatrixDetTrace41
import Proofs.General.AuxDefs62

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.aux_sym_7646
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S
open aux_sym_9078 (aux_sym_6975 aux_sym_2941 AuxNs196 aux_sym_822 aux_sym_345)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_7739 aux_sym_175 aux_sym_7858 aux_sym_8656 AuxNs4330)
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}

def aux_decl_724 {a b c d : Type} (f : c → a) (f' : d → b) : Matrix a b ℚ →ₗ[ℚ] Matrix c d ℚ :=
  ⟨⟨fun A => A.submatrix f f', fun _ _ => rfl⟩, fun _ _ => rfl⟩
def ex (R : Type) [Field R] {a b : Type} (f : aux_sym_3583 n ℚ →ₗ[ℚ] Matrix a b ℚ) : aux_sym_3583 n R →ₗ[R] Matrix a b R :=
  Fintype.linearCombination R fun i => aux_sym_3042 R (f (Pi.single i 1))
theorem eq_of_matrix_linear_map_lem_5 {R : Type} [Field R] [CharZero R] {a b : Type} (f : aux_sym_3583 n ℚ →ₗ[ℚ] Matrix a b ℚ) (φ : R →ₗ[ℚ] ℚ) (x : aux_sym_3583 n R) :
    (ex R f x).map φ = f (φ ∘ x) := by
  rw [pi_eq_sum_univ' (φ ∘ x), map_sum, ex, Fintype.linearCombination_apply]
  refine (map_sum (φ.mapMatrix (m := a) (n := b)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul f]
  exact eq_of_matrix_lem_18 φ _ _
section
variable {R : Type} [Field R] (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (v' : Matrix (Fin r) (aux_sym_6975 g) R) (S c d : AuxNs4330 r R)
theorem aux_eq_lem_13456 : (aux_sym_7739 a v v' S c d).submatrix (aux_sym_7858 g r ∘ .inl) (aux_sym_7858 g r ∘ .inr ∘ .inr) = v := by ext; simp [aux_sym_7739]
theorem aux_eq_lem_15497 : (aux_sym_7739 a v v' S c d).submatrix (aux_sym_7858 g r ∘ .inr ∘ .inl) (aux_sym_7858 g r ∘ .inr ∘ .inr) = S := by ext; simp [aux_sym_7739]
theorem aux_lem_24679 (t : R) (j : Fin r) : aux_sym_241 t a v S (aux_sym_7858 g r (.inr (.inr j))) (aux_sym_7858 g r (.inr (.inr j))) = t := by simp [aux_sym_241, aux_sym_7739]
theorem aux_lem_25542 : aux_sym_6869 0 v = 0 ∧ aux_sym_6869 v 0 = 0 ∧ aux_sym_6869 v v = 0 := by simp [aux_sym_6869]
end
theorem aux_lem_22816 {q : ℚ} {γ : AuxNs196 g ℚ} {b : aux_sym_8656 g r ℚ} {c : AuxNs4330 r ℚ} (h : AuxStruct101 q (γ - 1)) (h' : AuxStruct101 q b) (k : AuxStruct101 q (bᵀ * J (Fin g) ℚ * γ))
    (k' : AuxStruct101 q (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b))) : AuxStruct101 q (aux_sym_175 γ b c - 1) := fun i j => by
  obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨j, rfl⟩ := (aux_sym_7858 g r).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [aux_sym_175, aux_sym_7739, Matrix.sub_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
  exacts [by simpa [one_apply] using h i j, by simp, by simpa using h' i j, by simpa using k i j, by simp [one_apply],
    by simpa using k' i j, by simp, by simp, by simp [one_apply]]
theorem aux_lem_13385 : AuxStruct101 1 (J (Fin g) ℚ) := .aux_sym_7739 matrix_lem_98 aux_lem_851.aux_sym_191 aux_lem_851 matrix_lem_98
theorem aux_eq_lem_15628 {R : Type} [Field R] [CharZero R] : aux_sym_3042 R (J (Fin g) ℚ) = J (Fin g) R := by
  ext (i | i) (j | j) <;> simp [aux_sym_3042, J, one_apply, apply_ite]
theorem aux_lem_30949 {R : Type} [CommRing R] {A : AuxNs196 g R} (h : aux_sym_2941 A) : J (Fin g) R * Aᵀ = -(A * J (Fin g) R) := by
  have j := J_squared (Fin g) R
  unfold aux_sym_2941 at h
  linear_combination (norm := noncomm_ring) -(J (Fin g) R * h * J (Fin g) R) + J (Fin g) R * Aᵀ * j + j * A * J (Fin g) R

variable (e : AuxNs79 D μ₀ r B 𝔲)
def aux_decl_77 : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 g ℚ := aux_decl_724 (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) ∘ₗ e.ρ
def aux_sym_2167 : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_8656 g r ℚ := aux_decl_724 (aux_sym_7858 g r ∘ .inl) (aux_sym_7858 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def aux_sym_6886 : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs4330 r ℚ := aux_decl_724 (aux_sym_7858 g r ∘ .inr ∘ .inl) (aux_sym_7858 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def aux_decl_224 (j : Fin r) : Matrix (aux_sym_6975 g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨fun A i => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ aux_sym_2167 e)
def AuxNs5709 (F : Fin r → Matrix (Fin n) (aux_sym_6975 g) ℚ) : Prop := ∑ j, aux_decl_224 e j * F j = 1 ∧ (∀ j v, F j *ᵥ v ∈ G D ℚ 1) ∧
  ∀ i j, F i * aux_decl_224 e j = if i = j then aux_sym_918 D ℚ else 0
theorem aux_lem_8259 (j : Fin r) (x : aux_sym_3583 n ℚ) : aux_decl_224 e j *ᵥ x = fun i => aux_sym_2167 e x i j := by rw [← toLin'_apply, aux_decl_224, toLin'_toMatrix']; rfl
theorem aux_sym_9434 {A : AuxNs196 g ℚ} {x y : aux_sym_3583 n ℚ} : A * aux_sym_2167 e x = aux_sym_2167 e y ↔ ∀ j, A *ᵥ aux_decl_224 e j *ᵥ x = aux_decl_224 e j *ᵥ y := by
  simp only [aux_lem_8259]
  exact ⟨fun h j => funext fun i => congrFun (congrFun h i) j, fun h => Matrix.ext fun i j => congrFun (h j) i⟩
theorem inj {x y : aux_sym_3583 n ℚ} (h : e.ρ x = e.ρ y) (h' : e.α *ᵥ x = e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem aux_decl_349 : ∃ s : Matrix (Fin n) (Fin B.D.n) ℚ, e.α * s = 1 := by
  obtain ⟨s, h⟩ := (toLin' e.α).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (Module.finrank_fin_fun ℚ).symm))
  exact ⟨LinearMap.toMatrix' s, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', h, toLin'_one])⟩
theorem aux_eq_lem_4675 (x y : aux_sym_3583 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.aux_sym_1028 x).2.1, mulVec_mulVec]
variable {x y : aux_sym_3583 n ℚ} {k : ℕ}
theorem aux_eq_zero_lem_1253 (h : x ∈ G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := aux_decl_349 e
  have z : ∀ j, ∀ y ∈ G D ℚ j, (e.α *ᵥ y) ⬝ᵥ aux_sym_9261 B.D.L ℚ *ᵥ e.α *ᵥ x = 0 := fun j y m => by
    have := aux_eq_lem_8861 (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ y) (e.α *ᵥ x)
    rw [← aux_eq_lem_4675, ← aux_eq_lem_4675, show ad D.L ℚ D.w *ᵥ y = _ from m, show ad D.L ℚ D.w *ᵥ x = _ from h, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 B.D.mem) (funext fun i => ?_)
  have := aux_decl_456 (D := D) (s *ᵥ Pi.single i 1)
  rw [← one_mul ((_ *ᵥ _) i), ← single_dotProduct, ← one_mulVec (Pi.single i 1), ← hs, ← mulVec_mulVec, ← this, mulVec_add, mulVec_add,
    add_dotProduct, add_dotProduct, z _ _ (aux_lem_419 _), z _ _ (aux_sym_341 _), z _ _ (aux_sym_1112 _)]
  simp
theorem aux_sym_1668 (x : aux_sym_3583 n ℚ) : e.α *ᵥ AuxNs49 D ℚ *ᵥ x = e.α *ᵥ x := by
  conv_rhs => rw [← aux_decl_456 (D := D) x, mulVec_add, mulVec_add, aux_eq_zero_lem_1253 e (k := 0) (aux_sym_341 x), aux_eq_zero_lem_1253 e (k := 1) (aux_sym_1112 x), add_zero, add_zero]
theorem aux_iff_lem_1817 : e.α *ᵥ x = 0 ↔ AuxNs49 D ℚ * ad D.L ℚ x = 0 := by
  obtain ⟨s, hs⟩ := aux_decl_349 e
  refine ⟨fun h => aux_eq_lem_4159 fun v => ?_, fun h => aux_eq_zero_lem_300 B.D.mem (aux_eq_lem_4159 fun v => ?_)⟩
  · rw [aux_eq_lem_10219, ← mulVec_mulVec, e.inj.2.2.2 _ (aux_lem_419 x) ((aux_sym_1668 e x).trans h) _ (aux_lem_419 v), zero_mulVec]
  · rw [← one_mulVec v, ← hs, ← mulVec_mulVec, ← aux_eq_lem_4675, ← aux_sym_1668, mulVec_mulVec _ (AuxNs49 D ℚ), h, zero_mulVec, mulVec_zero, zero_mulVec]
theorem aux_sym_7481 : e.α *ᵥ D.w = 0 := (aux_iff_lem_1817 e).2 (aux_eq_lem_4159 fun v => by
  rw [aux_eq_lem_10219, ← mulVec_mulVec, show AuxNs49 D ℚ *ᵥ D.w = D.w from (aux_eq_zero_lem_1977 aux_sym_6643).1, show ad D.L ℚ D.w *ᵥ _ = _ from aux_lem_419 v]; simp)
variable (a : AuxStruct182)
include a
theorem aux_decl_453 {t A v S} (h : e.ρ x = aux_sym_241 t A v S) : aux_decl_77 e x = A ∧ aux_sym_2167 e x = v ∧ aux_sym_6886 e x = S :=
  ⟨(congrArg aux_sym_2832.aux_sym_8626 h).trans ((a.l.aux_sym_1008 g r).1 ℚ t t t A A v v S S).2.2.1, (congrArg (aux_decl_724 _ _) h).trans (aux_eq_lem_13456 ..),
    (congrArg (aux_decl_724 _ _) h).trans (aux_eq_lem_15497 ..)⟩
theorem aux_sym_5602 (x : aux_sym_3583 n ℚ) : (∃ t, e.ρ x = aux_sym_241 t (aux_decl_77 e x) (aux_sym_2167 e x) (aux_sym_6886 e x)) ∧ aux_sym_2941 (aux_decl_77 e x) ∧ (aux_sym_6886 e x).IsSymm := by
  obtain ⟨s, c, h⟩ := (e.aux_sym_1028 x).1
  obtain ⟨A, v, S, i, j, h⟩ := ((a.l.aux_sym_1008 g r).2.1 ℚ _ (-c)).1 ⟨s, by simpa using h⟩
  obtain ⟨rfl, rfl, rfl⟩ := aux_decl_453 e a h
  exact ⟨⟨_, h⟩, i, j⟩
theorem aux_eq_lem_11169 (c t : ℚ) (A : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S) : c • aux_sym_241 t A v S = aux_sym_241 (c * t) (c • A) (c • v) (c • S) := by
  have := ((a.l.aux_sym_1008 g r).1 ℚ t t (c - 1) A A v v S S).1
  simpa [sub_smul, sub_mul] using this
theorem aux_sym_1666 : e.ρ D.w = aux_sym_241 (-1) 0 0 0 := by rw [e.inj.2.2.1, aux_sym_2832.aux_sym_237, ← neg_one_smul ℚ, aux_eq_lem_11169 a]; simp
theorem aux_lem_26601 {t t'} (h : e.ρ x = aux_sym_241 t (aux_decl_77 e x) (aux_sym_2167 e x) (aux_sym_6886 e x)) (h' : e.ρ y = aux_sym_241 t' (aux_decl_77 e y) (aux_sym_2167 e y) (aux_sym_6886 e y)) :
    e.ρ (ad D.L ℚ x *ᵥ y) = aux_sym_241 0 (aux_decl_77 e x * aux_decl_77 e y - aux_decl_77 e y * aux_decl_77 e x) (aux_decl_77 e x * aux_sym_2167 e y - aux_decl_77 e y * aux_sym_2167 e x + t' • aux_sym_2167 e x - t • aux_sym_2167 e y)
      (aux_sym_6869 (aux_sym_2167 e x) (aux_sym_2167 e y) + (2 * t') • aux_sym_6886 e x - (2 * t) • aux_sym_6886 e y) := by
  rw [(e.aux_sym_1028 x).2.2, h, h']
  exact ((a.l.aux_sym_1008 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (aux_sym_5602 e a x).2.1 (aux_sym_5602 e a y).2.1
theorem aux_sym_332 (h : x ∈ G D ℚ k) : e.ρ ((k : ℚ) • x) = aux_sym_241 0 0 (aux_sym_2167 e x) ((2 : ℚ) • aux_sym_6886 e x) := by
  obtain ⟨p1, p2, aux_sym_838⟩ := aux_decl_453 e a (aux_sym_1666 e a)
  obtain ⟨t, ht⟩ := (aux_sym_5602 e a x).1
  rw [← show ad D.L ℚ D.w *ᵥ x = _ from h, aux_lem_26601 e a (t := -1) (by rw [p1, p2, aux_sym_838, aux_sym_1666 e a]) ht, p1, p2, aux_sym_838]
  simp [aux_sym_6869]
theorem aux_sym_6713 (h : x ∈ G D ℚ 0) : aux_sym_2167 e x = 0 ∧ aux_sym_6886 e x = 0 := by
  obtain ⟨-, p, q⟩ := aux_decl_453 e a (aux_sym_332 e a h)
  exact ⟨by simpa using p.symm, by simpa using q.symm⟩
theorem aux_decl_137 (h : x ∈ G D ℚ 1) : e.ρ x = aux_sym_241 0 0 (aux_sym_2167 e x) 0 := by
  have := aux_sym_332 e a h
  rw [Nat.cast_one, one_smul] at this
  rw [this, show aux_sym_6886 e x = 0 by linear_combination (norm := module) -(aux_decl_453 e a this).2.2, smul_zero]
theorem aux_decl_48 (h : x ∈ G D ℚ 2) : e.ρ x = aux_sym_241 0 0 0 (aux_sym_6886 e x) := by
  have := aux_sym_332 e a h
  have p := (aux_decl_453 e a this).2.1
  rw [map_smul, Nat.cast_ofNat] at p this
  rw [show aux_sym_2167 e x = 0 by linear_combination (norm := module) p] at this
  simpa [aux_eq_lem_11169 a, smul_smul] using congrArg ((2 : ℚ)⁻¹ • ·) this
theorem aux_sym_5409 (x : aux_sym_3583 n ℚ) : aux_decl_77 e (AuxNs49 D ℚ *ᵥ x) = aux_decl_77 e x ∧ aux_sym_2167 e (aux_sym_918 D ℚ *ᵥ x) = aux_sym_2167 e x ∧ aux_sym_6886 e (aux_sym_3199 D ℚ *ᵥ x) = aux_sym_6886 e x := by
  have h0 := aux_sym_6713 e a (aux_lem_419 x)
  have h1 := aux_decl_453 e a (aux_decl_137 e a (aux_sym_341 x))
  have h2 := aux_decl_453 e a (aux_decl_48 e a (aux_sym_1112 x))
  refine ⟨?_, ?_, ?_⟩ <;> conv_rhs => rw [← aux_decl_456 (D := D) x, map_add, map_add]
  exacts [by rw [h1.1, h2.1]; simp, by rw [h0.1, h2.2.1]; simp, by rw [h0.2, h1.2.2]; simp]
theorem aux_eq_lem_10443 (j : Fin r) : aux_decl_224 e j * aux_sym_918 D ℚ = aux_decl_224 e j := aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, aux_lem_8259, aux_lem_8259, (aux_sym_5409 e a v).2.1]
theorem mk (t : ℚ) (x y z : aux_sym_3583 n ℚ) : ∃ u, e.ρ u = aux_sym_241 t (aux_decl_77 e x) (aux_sym_2167 e y) (aux_sym_6886 e z) ∧ e.α *ᵥ u = e.α *ᵥ x := by
  obtain ⟨c, h⟩ := (aux_sym_5602 e a (AuxNs49 D ℚ *ᵥ x)).1
  refine ⟨AuxNs49 D ℚ *ᵥ x + (c - t) • D.w + (1 : ℚ) • aux_sym_918 D ℚ *ᵥ y + (1 : ℚ) • aux_sym_3199 D ℚ *ᵥ z, ?_, ?_⟩
  · simp only [map_add, map_smul]
    rw [h, aux_sym_1666 e a, aux_decl_137 e a (aux_sym_341 y), aux_decl_48 e a (aux_sym_1112 z), (aux_sym_6713 e a (aux_lem_419 x)).1, (aux_sym_6713 e a (aux_lem_419 x)).2, (aux_sym_5409 e a x).1, (aux_sym_5409 e a y).2.1, (aux_sym_5409 e a z).2.2]
    simp only [((a.l.aux_sym_1008 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp
  · simp only [mulVec_add, mulVec_smul, aux_sym_1668, aux_sym_7481, aux_eq_zero_lem_1253 e (k := 0) (aux_sym_341 y), aux_eq_zero_lem_1253 e (k := 1) (aux_sym_1112 z), smul_zero, add_zero]
theorem aux_decl_695 : ∃ F, AuxNs5709 e F := by
  have c : ∀ v : Fin r → aux_sym_3583 n ℚ, (fun i => ∑ j, e.ρ (v j) (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j)))) = ∑ j, aux_decl_224 e j *ᵥ v j :=
    fun v => funext fun i => by simp only [Finset.sum_apply, aux_lem_8259]; rfl
  choose v m h using fun k : aux_sym_6975 g => e.col.surjOn (Set.mem_univ (Pi.single k 1))
  have h1 : ∑ j, aux_decl_224 e j * (of fun l k => v k j l) = 1 := Matrix.ext fun i k => by
    have := congrFun ((c _).symm.trans (h k)) i
    rw [Finset.sum_apply] at this
    rw [Matrix.sum_apply, one_apply, ← Pi.single_apply k (1 : ℚ) i, ← this]; rfl
  have h2 : ∀ j u, (of fun l k => v k j l) *ᵥ u ∈ G D ℚ 1 := fun j u => by
    rw [mulVec_eq_sum]
    exact sum_mem fun k _ => by rw [op_smul_eq_smul]; exact (G D ℚ 1).smul_mem _ (m k j)
  refine ⟨_, h1, h2, fun i j => aux_eq_lem_4159 fun x => ?_⟩
  refine (congrFun (e.col.injOn (x₁ := fun i => ((of fun l k => v k i l) * aux_decl_224 e j) *ᵥ x) (x₂ := fun i => (if i = j then aux_sym_918 D ℚ else 0) *ᵥ x)
    (fun i => by simp only [← mulVec_mulVec]; exact h2 i _) (fun i => ?_) ((c _).trans (.trans ?_ (c _).symm))) i)
  · by_cases h : i = j <;> simp only [h, if_true, if_false, zero_mulVec]
    exacts [aux_sym_341 x, (G D ℚ 1).zero_mem]
  · simp only [mulVec_mulVec, ← sum_mulVec, ← Matrix.mul_assoc, ← Matrix.sum_mul, h1, Matrix.one_mul]
    rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), if_pos rfl, aux_eq_lem_10443 e a]
variable (h₀ : μ₀ ∈ aux_sym_8060 D)
include h₀
omit a in
theorem aux_sym_1853 : aux_sym_3053 D := let ⟨_, _, _, p, _⟩ := h₀; aux_sym_9502 p
theorem aux_sym_198 (x : aux_sym_3583 n ℚ) : e.ρ x = aux_sym_241 (-aux_sym_8248 D ℚ x) (aux_decl_77 e x) (aux_sym_2167 e x) (aux_sym_6886 e x) := by
  obtain ⟨t, h⟩ := (aux_sym_5602 e a x).1
  refine h.trans (((a.l.aux_sym_1008 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨?_, rfl, rfl, rfl⟩)
  by_cases z : aux_sym_3199 D ℚ = 0
  · obtain ⟨J, -, -, p, -⟩ := id h₀
    obtain ⟨χ, p1⟩ := p.2.2.1
    have aux_sym_7014 : aux_sym_918 D ℚ = 0 := eq_of_matrix_lem_194 (R := ℝ) (aux_eq_lem_4477.trans (aux_eq_lem_4159 fun v => by
      by_contra c
      have := (p1 _ (aux_sym_341 v)).2 (by simpa [aux_sym_3042] using c)
      rw [← (aux_sym_8228 (aux_lem_12509 (aux_sym_341 v) (aux_lem_12509 p.1 (aux_sym_341 v)))).2.2, ← aux_eq_lem_5326, z] at this
      simp [aux_sym_3042] at this))
    have w : D.w = 0 := (aux_sym_9502 p).resolve_right (by
      rw [aux_eq_lem_5002, trace_eq_lem_82 D.w, show ad D.L ℚ D.w = 0 from aux_eq_lem_4159 fun v => by
        have := aux_lem_419 (D := D) v
        rw [show AuxNs49 D ℚ *ᵥ v = v by simpa [z, aux_sym_7014] using aux_decl_456 (D := D) v] at this
        simpa using (show ad D.L ℚ D.w *ᵥ v = _ from this)]
      simp)
    have := aux_sym_1666 e a
    rw [w, map_zero, ← zero_smul ℚ (aux_sym_241 0 0 0 0), aux_eq_lem_11169 a] at this
    exact .inl ((((a.l.aux_sym_1008 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 this).1.resolve_right (by simp))
  · obtain ⟨v, c⟩ := not_forall.1 (mt aux_eq_lem_4159 z)
    have m := aux_sym_1112 (D := D) v
    have p := aux_decl_453 e a (aux_decl_48 e a m)
    have := (aux_decl_453 e a (aux_lem_26601 e a h (t' := 0) (by rw [p.1, p.2.1, aux_decl_48 e a m, p.2.2]))).2.2
    rw [aux_eq_lem_7754 (aux_sym_1853 h₀) x m, map_smul, p.2.1, (aux_lem_25542 _).2.1, mul_zero, zero_smul, add_zero, zero_sub, eq_neg_iff_add_eq_zero, ← add_smul] at this
    refine .inr (by linear_combination 2⁻¹ * (smul_eq_zero.1 this).resolve_right fun s => c (e.inj.2.1 _ ?_ (aux_eq_zero_lem_1253 e m) ▸ by simp))
    rw [aux_decl_48 e a m, s, ← zero_smul ℚ (aux_sym_241 0 0 0 0), aux_eq_lem_11169 a]; simp
theorem aux_eq_lem_5168 (x y : aux_sym_3583 n ℚ) : aux_decl_77 e (ad D.L ℚ x *ᵥ y) = aux_decl_77 e x * aux_decl_77 e y - aux_decl_77 e y * aux_decl_77 e x ∧
    aux_sym_2167 e (ad D.L ℚ x *ᵥ y) = aux_decl_77 e x * aux_sym_2167 e y - aux_decl_77 e y * aux_sym_2167 e x + -aux_sym_8248 D ℚ y • aux_sym_2167 e x - -aux_sym_8248 D ℚ x • aux_sym_2167 e y ∧
    aux_sym_6886 e (ad D.L ℚ x *ᵥ y) = aux_sym_6869 (aux_sym_2167 e x) (aux_sym_2167 e y) + (2 * -aux_sym_8248 D ℚ y) • aux_sym_6886 e x - (2 * -aux_sym_8248 D ℚ x) • aux_sym_6886 e y :=
  aux_decl_453 e a (aux_lem_26601 e a (aux_sym_198 e a h₀ x) (aux_sym_198 e a h₀ y))
omit a h₀ in
theorem aux_lem_6188 (h : AuxNs49 D ℚ *ᵥ y = 0) : aux_sym_8248 D ℚ y = 0 := by
  rw [← aux_decl_456 (D := D) y, h, zero_add, aux_sym_8248, add_dotProduct, ← aux_sym_8248, ← aux_sym_8248, aux_eq_zero_lem_767 (k := 0) (aux_sym_341 y), aux_eq_zero_lem_767 (k := 1) (aux_sym_1112 y), add_zero]
theorem aux_sym_7835 (x : aux_sym_3583 n ℚ) (h : AuxNs49 D ℚ *ᵥ y = 0) : aux_decl_77 e x * aux_sym_2167 e y = aux_sym_2167 e (ad D.L ℚ x *ᵥ y - aux_sym_8248 D ℚ x • y) := by
  rw [map_sub, map_smul, (aux_eq_lem_5168 e a h₀ x y).2.1, aux_lem_6188 h, ← (aux_sym_5409 e a y).1, h]; simp
theorem aux_sym_4233 (h' : AuxNs49 D ℚ *ᵥ x = 0) (h : AuxNs49 D ℚ *ᵥ y = 0) : aux_sym_6869 (aux_sym_2167 e x) (aux_sym_2167 e y) = aux_sym_6886 e (ad D.L ℚ x *ᵥ y) := by
  rw [(aux_eq_lem_5168 e a h₀ x y).2.2, aux_lem_6188 h, aux_lem_6188 h']; simp
end AuxNs1671.aux_sym_7646
