import Proofs.General.AuxDefs62
import Proofs.Matrix.MatrixLinearMapRingHom20
import Proofs.Matrix.MatrixDetLinearMap21
import Proofs.Polynomial.PolyMatrixTraceEq3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 aux_sym_6671.aux_sym_2902.AuxNs2056
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_2941 aux_sym_5458 aux_sym_5808)

section
variable {E F : AuxStruct54} {α : Matrix (Fin F.n) (Fin E.n) ℚ} {U : aux_sym_5898 E.n} {y : aux_sym_3583 E.n ℝ} {z : aux_sym_3583 F.n ℝ}
structure aux_sym_8165 (E F : AuxStruct54) (α : Matrix (Fin F.n) (Fin E.n) ℚ) : Prop where
  inj : Function.Injective (aux_sym_4062 α).mulVecLin
  aux_sym_1028 : ∀ a b, α *ᵥ (ad E.L ℚ a *ᵥ b) = ad F.L ℚ (α *ᵥ a) *ᵥ (α *ᵥ b)
variable (h : aux_sym_8165 E F α)
include h
theorem aux_sym_8165.aux_sym_208 : aux_sym_4062 α *ᵥ y ∈ aux_sym_4713 (U.map α.mulVecLin) ↔ y ∈ aux_sym_4713 U := by
  rw [aux_lem_7492]
  exact ⟨fun ⟨_, a, e⟩ => h.inj e ▸ a, fun a => ⟨y, a, rfl⟩⟩
theorem aux_sym_8165.aux_sym_60 : F.Sub (U.map α.mulVecLin) ↔ E.Sub U :=
  ⟨fun s a u b v => by
    rw [← aux_iff_lem_1369, ← h.aux_sym_208, eq_of_matrix_lem_481, aux_iff_lem_1369, h.aux_sym_1028]
    exact s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩, by
    rintro s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩
    exact ⟨_, s a u b v, h.aux_sym_1028 a b⟩⟩
variable (r : ∀ w, ad F.L ℝ z *ᵥ (aux_sym_4062 α *ᵥ w) = aux_sym_4062 α *ᵥ (ad E.L ℝ y *ᵥ w)) (hz : z ∈ F.X)
include r hz
theorem aux_sym_8165.aux_sym_9307 (o : E.aux_sym_5787 U y) : F.aux_sym_5787 (U.map α.mulVecLin) z := ⟨hz, h.aux_sym_60.2 o.2.1, by
  rintro _ ⟨a, u, rfl⟩
  rw [mulVecLin_apply, ← eq_of_matrix_lem_481, r]
  exact h.aux_sym_208.2 (o.2.2 a u)⟩
theorem aux_sym_8165.aux_sym_5355 : F.aux_sym_5355 (U.map α.mulVecLin) z = E.aux_sym_5355 U y := by
  have : aux_sym_4713 (U.map α.mulVecLin) ⊓ F.pp z = (aux_sym_4713 U ⊓ E.pp y).map (aux_sym_4062 α).mulVecLin := by
    rw [aux_lem_7492]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨w, a, rfl⟩, b⟩
      refine ⟨w, ⟨a, -(ad E.L ℝ y *ᵥ w), h.inj ?_⟩, rfl⟩
      have := aux_eq_lem_12914 hz b
      rw [mulVecLin_apply, r, r] at this
      simp only [mulVecLin_apply, mulVec_neg, this, neg_neg]
    · rintro _ ⟨_, ⟨a, w, rfl⟩, rfl⟩
      exact ⟨⟨_, a, rfl⟩, _, r w⟩
  rw [AuxStruct54.aux_sym_5355, this, ← (Submodule.equivMapOfInjective _ h.inj _).finrank_eq]
  rfl
end

variable {g : ℕ}
section
variable {R : Type} [CommRing R]
variable (R g) in
def aux_sym_6886 : (AuxNs196 g R × AuxNs196 g R) →ₐ[R] AuxNs196 (g + g) R := (reindexAlgEquiv R R (aux_sym_2832.aux_sym_7858 g g)).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
theorem aux_eq_lem_6402 (p : AuxNs196 g R × AuxNs196 g R) : aux_sym_6886 g R p = reindex (aux_sym_2832.aux_sym_7858 g g) (aux_sym_2832.aux_sym_7858 g g) (fromBlocks p.1 0 0 p.2) := rfl
theorem aux_eq_lem_11720 {A : AuxNs196 (g + g) R} {p : AuxNs196 g R × AuxNs196 g R}
    (h : ∀ u v, A (aux_sym_2832.aux_sym_7858 g g u) (aux_sym_2832.aux_sym_7858 g g v) = fromBlocks p.1 0 0 p.2 u v) : A = aux_sym_6886 g R p :=
  Matrix.ext fun a b => by rw [aux_eq_lem_6402, reindex_apply, submatrix_apply, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem aux_injective_lem_89 : Function.Injective (aux_sym_6886 g R) := fun _ _ h =>
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  Prod.ext this.1 this.2.2.2
theorem aux_lem_29793 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A B : AuxNs196 g R) :
    (aux_sym_6886 g R (A, B)).map f = aux_sym_6886 g S (A.map f, B.map f) := by
  simp only [aux_eq_lem_6402, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h]
theorem aux_eq_lem_15512 (A B : AuxNs196 g R) : (aux_sym_6886 g R (A, B))ᵀ = aux_sym_6886 g R (Aᵀ, Bᵀ) := by
  simp only [aux_eq_lem_6402, transpose_reindex, fromBlocks_transpose, transpose_zero]
theorem aux_eq_lem_9677 : J (Fin (g + g)) R = aux_sym_6886 g R (J (Fin g) R, J (Fin g) R) := aux_eq_lem_11720 fun u v => by
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [aux_sym_2832.aux_sym_7858, Matrix.J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
theorem aux_lem_29190 {A B : AuxNs196 g R} (a : aux_sym_2941 A) (b : aux_sym_2941 B) : aux_sym_2941 (aux_sym_6886 g R (A, B)) := by
  rw [aux_sym_2941, aux_eq_lem_9677, aux_eq_lem_15512, ← map_mul, ← map_mul, ← map_add, ← map_zero (aux_sym_6886 g R)]
  exact congrArg _ (Prod.ext a b)
theorem aux_eq_lem_14599 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (c : Fin n → AuxNs196 g ℤ) (c' : Fin n' → AuxNs196 g ℤ) (x : aux_sym_3583 n R) (x' : aux_sym_3583 n' R) :
    aux_sym_74 R (aux_sym_5035 e c c') (aux_sym_5035 e x x') = aux_sym_74 R c x + aux_sym_74 R c' x' := by
  simp only [aux_eq_lem_14167, ← e.sum_comp, aux_eq_lem_15578, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
end
theorem aux_eq_lem_2419 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (γ : aux_sym_5527 n) (δ : aux_sym_5527 n') (x : aux_sym_3583 n ℚ) (x' : aux_sym_3583 n' ℚ) :
    aux_sym_5088 (aux_sym_352 e γ δ) *ᵥ aux_sym_5035 e x x' = aux_sym_5035 e (aux_sym_5088 γ *ᵥ x) (aux_sym_5088 δ *ᵥ x') := by rw [aux_sym_5088, aux_lem_32126, aux_eq_lem_2886]; rfl

variable {B B' : AuxNs6218 g} {B₂ : AuxNs6218 (g + g)} {E₂ : AuxStruct54} (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n)
  (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (b : Fin B.aux_sym_9779.n → AuxNs196 g ℤ) (b' : Fin B'.aux_sym_9779.n → AuxNs196 g ℤ) (b₂ : Fin B₂.aux_sym_9779.n → AuxNs196 (g + g) ℤ)
structure aux_sym_8736 (Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ) : Prop where
  (p : auxDef_688 e) (p₂ : auxDef_688 e₂) (m : aux_sym_6412 B.aux_sym_9779 b B.π) (m' : aux_sym_6412 B'.aux_sym_9779 b' B'.π) (m₂ : aux_sym_6412 B₂.aux_sym_9779 b₂ B₂.π)
  ex : ∀ (R : Type) [CommRing R] a d a' d', ∃ s, Λ.map (Int.cast : ℤ → R) *ᵥ aux_sym_5035 e₂ (aux_sym_5035 B.e a d) (aux_sym_5035 B'.e a' d') =
    aux_sym_5035 B₂.e s (aux_sym_5035 e d d') ∧ aux_sym_74 R b₂ s = aux_sym_6886 g R (aux_sym_74 R b a, aux_sym_74 R b' a')
variable {e e₂ b b' b₂}
theorem aux_exists_lem_402 (p : auxDef_688 e) (p₂ : auxDef_688 e₂) (m : aux_sym_6412 B.aux_sym_9779 b B.π) (m' : aux_sym_6412 B'.aux_sym_9779 b' B'.π) (m₂ : aux_sym_6412 B₂.aux_sym_9779 b₂ B₂.π) :
    ∃ Λ, aux_sym_8736 e e₂ b b' b₂ Λ := by
  have z : ∀ n, aux_sym_2941 (0 : AuxNs196 n ℤ) := fun n => (matrixSubmoduleDef_12 n ℤ).zero_mem
  choose u hu using fun i => m₂.aux_sym_625 (aux_sym_5035 e₂ (aux_sym_5035 B.e (fun i => aux_sym_6886 g ℤ (b i, 0)) 0) (aux_sym_5035 B'.e (fun i => aux_sym_6886 g ℤ (0, b' i)) 0) i) (by
    obtain ⟨i | i, rfl⟩ := e₂.surjective i
    · obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> rw [aux_eq_lem_15578, Sum.elim_inl, aux_eq_lem_15578]
      exacts [aux_lem_29190 (m.sp i) (z _), z _]
    · obtain ⟨i | i, rfl⟩ := B'.e.surjective i <;> rw [aux_eq_lem_15578, Sum.elim_inr, aux_eq_lem_15578]
      exacts [aux_lem_29190 (z _) (m'.sp i), z _])
  refine ⟨Matrix.of (aux_sym_5035 B₂.e (fun i k => u k i) (aux_sym_5035 e (fun i => Pi.single (e₂ (.inl (B.e (.inr i)))) 1)
    fun i => Pi.single (e₂ (.inr (B'.e (.inr i)))) 1)), p, p₂, m, m', m₂, fun R _ a d a' d' => ?_⟩
  generalize hw : aux_sym_5035 e₂ (aux_sym_5035 B.e a d) (aux_sym_5035 B'.e a' d') = w
  refine ⟨∑ k, w k • (Int.castRingHom R ∘ u k), (aux_eq_lem_10637 _ _ fun v : aux_sym_3583 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
    ((aux_iff_lem_1301 _ _ _ _).2 ⟨funext fun i => by simp [dotProduct, mul_comm], (aux_eq_lem_10637 _ _ fun v : aux_sym_3583 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
      ((aux_iff_lem_1301 _ _ _ _).2 ⟨funext fun i => ?_, funext fun i => ?_⟩)⟩), ?_⟩
  · simp [dotProduct, Pi.single_apply, ← hw, aux_eq_lem_15578]
  · simp [dotProduct, Pi.single_apply, ← hw, aux_eq_lem_15578]
  · simp only [map_sum, map_smul, ← eq_of_ring_hom_lem_126, hu]
    refine (aux_eq_lem_14167 w).symm.trans ?_
    rw [← hw, aux_eq_lem_14599, aux_eq_lem_14599, aux_eq_lem_14599]
    simp only [aux_eq_lem_14167, aux_lem_29793 (Int.cast : ℤ → R) Int.cast_zero, Pi.zero_apply, Matrix.map_zero (Int.cast : ℤ → R) Int.cast_zero, smul_zero, Finset.sum_const_zero,
      add_zero, ← map_smul, ← map_sum, ← map_add]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem aux_sym_1139 {R : Type} (w : aux_sym_3583 E₂.n R) : ∃ a d a' d', w = aux_sym_5035 e₂ (aux_sym_5035 B.e a d) (aux_sym_5035 B'.e a' d') := by
  obtain ⟨u, v, rfl⟩ := aux_sym_1815 e₂ w
  obtain ⟨a, d, rfl⟩ := aux_sym_1815 B.e u
  obtain ⟨a', d', rfl⟩ := aux_sym_1815 B'.e v
  exact ⟨a, d, a', d', rfl⟩
variable {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem eq_of_matrix_lem_420 {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : aux_sym_4062 (A.map (Int.cast : ℤ → ℚ)) = A.map (Int.cast : ℤ → ℝ) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
variable (h : aux_sym_8736 e e₂ b b' b₂ Λ)
include h
section
variable {R : Type} [Field R] [CharZero R]
theorem aux_sym_8736.iff {a d a' d' s t} : Λ.map (Int.cast : ℤ → R) *ᵥ aux_sym_5035 e₂ (aux_sym_5035 B.e a d) (aux_sym_5035 B'.e a' d') = aux_sym_5035 B₂.e s t ↔
    aux_sym_74 R b₂ s = aux_sym_6886 g R (aux_sym_74 R b a, aux_sym_74 R b' a') ∧ t = aux_sym_5035 e d d' := by
  obtain ⟨s', u, v⟩ := h.ex R a d a' d'
  rw [u, ← v, aux_iff_lem_1301, h.m₂.aux_sym_9417.eq_iff, eq_comm, eq_comm (a := t)]
theorem aux_sym_8736.inj : Function.Injective (Λ.map (Int.cast : ℤ → R)).mulVecLin := (injective_iff_map_eq_zero _).2 fun w z => by
  obtain ⟨a, d, a', d', rfl⟩ := aux_sym_1139 (e₂ := e₂) w
  obtain ⟨u, v⟩ := h.iff.1 (z.trans aux_eq_zero_lem_1992.symm)
  have u := aux_injective_lem_89 ((map_zero (aux_sym_6886 g R)).trans ((map_zero _).symm.trans u))
  obtain ⟨rfl, rfl⟩ := (aux_iff_lem_1301 _ _ _ _).1 (aux_eq_zero_lem_1992.trans v)
  rw [← h.m.aux_sym_9417 ((map_zero _).trans (congrArg Prod.fst u)), ← h.m'.aux_sym_9417 ((map_zero _).trans (congrArg Prod.snd u)), aux_eq_zero_lem_1992, aux_eq_zero_lem_1992,
    aux_eq_zero_lem_1992]
theorem aux_sym_8736.aux_sym_1028 (v w : aux_sym_3583 E₂.n R) : Λ.map (Int.cast : ℤ → R) *ᵥ (ad E₂.L R v *ᵥ w) =
    ad B₂.E.L R (Λ.map Int.cast *ᵥ v) *ᵥ (Λ.map Int.cast *ᵥ w) := by
  obtain ⟨a, d, a', d', rfl⟩ := aux_sym_1139 (e₂ := e₂) v
  obtain ⟨c, f, c', f', rfl⟩ := aux_sym_1139 (e₂ := e₂) w
  obtain ⟨s, u, v⟩ := h.ex R a d a' d'
  obtain ⟨t, u', v'⟩ := h.ex R c f c' f'
  rw [u, u', aux_eq_lem_15649 h.p₂, aux_eq_lem_15649 B.aux_sym_10405, aux_eq_lem_15649 B'.aux_sym_10405, aux_eq_lem_15649 B₂.aux_sym_10405, h.iff, h.m₂.aux_sym_1028, h.m.aux_sym_1028, h.m'.aux_sym_1028, v, v', ← map_mul, ← map_mul,
    ← map_sub]
  exact ⟨rfl, aux_eq_lem_15649 h.p ..⟩
end
theorem aux_sym_8736.aux_sym_8738 : aux_sym_8165 E₂ B₂.E (Λ.map Int.cast) := ⟨by rw [eq_of_matrix_lem_420]; exact h.inj, h.aux_sym_1028⟩
theorem aux_sym_8736.aux_decl_416 (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (lv : F.aux_sym_3085) {γ} (m : γ ∈ E₂.aux_sym_5807 3) : ∃ η, aux_sym_6671.auxDef_4889 B₂.E.L B₂.E.y₀ η ∧
    ∀ w, aux_sym_5088 η *ᵥ (Λ.map Int.cast *ᵥ w) = Λ.map Int.cast *ᵥ (aux_sym_5088 γ *ᵥ w) := by
  obtain ⟨_, u, _, u', rfl⟩ := (aux_iff_lem_81 h.p₂ lv dvd_rfl γ).1 m
  obtain ⟨α, v, δ, t, rfl⟩ := (aux_iff_lem_81 B.aux_sym_10405 lv dvd_rfl _).1 u
  obtain ⟨α', v', δ', t', rfl⟩ := (aux_iff_lem_81 B'.aux_sym_10405 lv dvd_rfl _).1 u'
  obtain ⟨β, q⟩ := h.m.aux_sym_2719 aux_sym_1247 l1 (((lv _ 3).1 _).1 v).1
  obtain ⟨β', q'⟩ := h.m'.aux_sym_2719 aux_sym_1247 l1 (((lv _ 3).1 _).1 v').1
  let β₂ : aux_sym_5458 (g + g) := ⟨aux_sym_6886 g ℤ (β.1, β'.1), by
    rw [SymplecticGroup.mem_iff, aux_eq_lem_9677, aux_eq_lem_15512, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext β.2 β'.2)⟩
  obtain ⟨α₂, s, q₂⟩ := h.m₂.aux_sym_5902 aux_sym_1247 β₂
  refine ⟨aux_sym_352 B₂.e α₂ (aux_sym_352 e δ δ'), (aux_iff_lem_1739 B₂.aux_sym_10405 _ _).2 ⟨s, (aux_iff_lem_1739 h.p _ _).2
    ⟨(((lv _ 3).1 _).1 t).1, (((lv _ 3).1 _).1 t').1⟩⟩, fun w => ?_⟩
  obtain ⟨a, d, a', d', rfl⟩ := aux_sym_1139 (e₂ := e₂) w
  obtain ⟨c, k, k'⟩ := h.ex ℚ a d a' d'
  have i : β₂.1.map (Int.castRingHom ℚ) * β₂⁻¹.1.map (Int.castRingHom ℚ) = 1 := by
    rw [← Matrix.map_mul, aux_sym_9078.aux_sym_918.aux_eq_lem_14113]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  simp only [k, aux_eq_lem_2419]
  refine (h.iff.2 ⟨aux_decl_336 i ((q₂.map (Int.castRingHom ℚ) c).symm.trans ?_), rfl⟩).symm
  rw [k', show β₂.1.map (Int.castRingHom ℚ) = _ from aux_lem_29793 _ (map_zero _) _ _, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (q.map (Int.castRingHom ℚ) a) (q'.map (Int.castRingHom ℚ) a'))
end AuxNs1671.T
