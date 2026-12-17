import Proofs.Matrix.MatrixZmodPrime32
import Proofs.WittVector.MeasureIntegralWitt

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs1970

variable {p : ℕ} [Fact p.Prime]

theorem aux_injective_lem_13 {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => algHomZmodDef_7 (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem zmod_dist_le_lem_14 {W : aux_sym_1256.zmodPrimeDef_17 p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F)
    (s : OnePoint (aux_sym_1256.aux_sym_7932 p)) :
    dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u s) (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := aux_injective_lem_13 hN
  refine (aux_sym_1256.dist_sum_le_lem_6 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem aux_sym_4301 [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
    {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
    (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) {w w' : Matrix σ A (AuxNs265 p)} (a : σ × Fin n → ℝ≥0)
    (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    (hw : AuxNs564 w) (hw' : AuxNs564 w') : aux_sym_2804 (ξ Z w a) = aux_sym_2804 (ξ Z w' a) := by
  have h := hR.gram Z w a a aux_sym_5944 hw
  have h' := hR.gram Z w' a a aux_sym_5944 hw'
  rw [AuxNs3948.aux_sym_2604] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (AuxNs3948.aux_sym_6881 _) (AuxNs3948.aux_sym_6881 _) two_ne_zero).1 h

end AuxNs1970

open AuxNs1970 in
theorem aux_lem_20175 : AuxNs1970 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s aux_sym_5944 hw hinj hI hN hs
  set z : AuxNs265 p → W.M.F := fun t => ξ Z (matrixDef_287 top bot t w) a
  set X := aux_sym_2804 (ξ Z w a)
  have hX : 0 ≤ X := AuxNs3948.aux_sym_6881 _
  have hzs : aux_sym_2804 (z s) = X :=
    aux_sym_4301 hR Z a aux_sym_5944 (AuxNs4887.AuxNs3897.of_matrix_lem_276 hinj s hw) hw
  have hex := hE Z w a top bot k N s aux_sym_5944 hw hinj hI hN hs
  have hd := zmod_dist_le_lem_14 hN u (fun v => z (N v : AuxNs265 p)) (auxDef_5373 s)
  have hip := dist_le_lem_5 (z s) (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) (fun v => z (N v : AuxNs265 p))
      (auxDef_5373 s))
    (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s))
  rw [aux_sym_876 (z s), aux_sym_876 (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : AuxNs265 p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : AuxNs265 p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : AuxNs265 p))) - aux_sym_2564 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold aux_sym_2564 at hex ⊢
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs5935

theorem eq_of_matrix_zmod_lem_93 {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}
    {ζ : AuxNs5297 W n}
    {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ} (hR : MatrixZmodNnrealStruct ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A]
        [Fintype σ]
    [DecidableEq σ] {Z : A → aux_sym_1797 → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω))
    {w w' : Matrix σ A (AuxNs265 p)}
    (hw : AuxNs564 w) (hw' : AuxNs564 w') (a : σ × Fin n → ℝ≥0) :
    aux_sym_6129 (ξ Z w' a) (ξ Z w' a) = aux_sym_2804 (ξ Z w a) ^ 2 := by
  rw [← aux_sym_2604, hR.gram Z w' a a aux_sym_5944 hw', hR.gram Z w a a aux_sym_5944 hw]

theorem sum_le_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (W : aux_sym_1256.zmodPrimeDef_17 p) {k : ℕ}
    {N : Fin k → OnePoint (aux_sym_1256.aux_sym_7932 p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M) (hc : c.AuxNs1207)
    (s : OnePoint (aux_sym_1256.aux_sym_7932 p)) :
    ∑ v, c.aux_sym_281 (N v) (u v) - c.aux_sym_92 ≤ aux_sym_6129 (aux_decl_254 p N u s) (c.aux_sym_347 s) := by
  classical
  have hle := (aux_sym_1256.aux_lem_17755 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [aux_sym_10033.AuxNs4528.AuxNs6552, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have h_step_23817 := aux_sym_10033.AuxNs4528.aux_le_lem_412 c (aux_sym_1256.aux_sym_48 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [aux_sym_1256.aux_eq_lem_14502] at h_step_23817
  unfold aux_decl_254
  rw [aux_sym_876]
  linarith

end AuxNs5935

open AuxNs5935 in
theorem aux_lem_32296 : AuxNs5935 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s aux_sym_5944 hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s aux_sym_5944 hw hinj hI hN hs
  have hK : Function.Injective (fun v => algHomZmodDef_7 (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sum_le_of_prime_lem_5 W hK (fun v => ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) c hc.fin
      (auxDef_5373 s)
  rw [hc.fib] at key
  have aux_sym_8921 := hc.deg
  simp only [eq_of_matrix_zmod_lem_93 hR aux_sym_5944 hw (AuxNs4887.AuxNs3897.of_matrix_lem_276 hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_8921
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs2849

theorem aux_injective_lem_164 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section AuxNs972

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_eq_lem_773 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot))
    (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ aux_sym_8036
    have h : top β' ≠ top β := fun h => aux_sym_8036 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem eq_of_matrix_lem_399 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : AuxNs265 p)
    (w : Matrix σ A (AuxNs265 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixDef_287 top bot t w α = matrixDef_187 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixDef_287, matrixDef_187, sum_eq_lem_773 hinj β]
    simp
  · simp [matrixDef_287, matrixDef_187, hsep]

theorem of_matrix_lem_116 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : AuxNs265 p)
    (w : Matrix σ A (AuxNs265 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixDef_187 (top β) (bot β) (t' - u) (matrixDef_287 top bot u w) α =
        matrixDef_187 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixDef_287, matrixDef_187, sum_eq_lem_773 hinj β]
    simp [hsep]
    ring
  · simp [matrixDef_287, matrixDef_187, hsep]

end AuxNs972

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
  {ξ : matrixZmodNnrealDef_2 W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → aux_sym_1797 → ZMod (p ^ n)}

theorem eq_of_matrix_nnreal_lem_9 (hr : MatrixZmodNnrealStruct ζ ξ κ) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (S : σ → Prop)
    [DecidablePred S]
    {M M' : Matrix σ A (AuxNs265 p)} (hM : AuxNs564 M) (hM' : AuxNs564 M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a aux_sym_5944 hM hs,
      hr.sub Z M' (Function.Embedding.subtype S) a aux_sym_5944 hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

end AuxNs2849

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end
