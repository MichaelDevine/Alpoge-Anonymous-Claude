import Proofs.IntermediateField.IntermediateFieldPolyMatrix28
import Proofs.NumberField.NumberFieldMatrixDet64
import Proofs.Matrix.MatrixTraceSubmoduleLe2
import Proofs.Polynomial.PolyMatrixRingHom14
import Proofs.Polynomial.PolyMatrixTraceEq8
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.General.AuxLeLemmas198
import Proofs.Matrix.MatrixDetSubmodule52
import Proofs.MvPolynomial.MvpolyMatrixDetEq71

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.W.AuxNs525
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_10278 aux_sym_4729.AuxNs915
open aux_sym_6671.W (aux_sym_2804 aux_sym_1372 aux_sym_816 AuxNs5263 aux_sym_4831 auxDef_194 aux_sym_8415 auxDef_2239)
open aux_sym_4729.K (aux_sym_10768 aux_sym_2733 aux_sym_5)

def submoduleDef_23 : Prop := ∀ (D₀ : AuxStruct54) y₀ (s : aux_sym_5046 D₀.n ℚ) P₀ n R, aux_sym_2788 D₀ R → n ≤ R → auxDef_6426 ℝ R y₀ → AuxNs4330 R s → auxDef_194 D₀ → y₀ ∈ D₀.X →
  (∀ ω ∈ auxDef_2239 D₀, ω * s = s * ω) → AuxNs176 D₀ P₀ → (∀ W : Submodule ℝ (aux_sym_3583 D₀.n ℝ), (∀ x ∈ W, P₀ *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D₀.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₀.pp y₀, aux_sym_1372 s *ᵥ v = v → ad D₀.L ℝ v *ᵥ x ∈ W) → W = ⊥) → ∀ (D : AuxStruct54) ι (Y : ℕ) (t : aux_sym_5046 D.n ℚ), auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι Y Y →
  t * ι = ι * s → (∀ ω ∈ auxDef_2239 D, ω * t = t * ω) → ∀ l α, N.AuxNs120 D α → l * α = α * aux_sym_1372 t → AuxNs262 D l (α *ᵥ aux_sym_816 ι y₀) → ∀ (Z k : ℕ) f, 0 < k → D.aux_sym_8435 f →
  (∀ x ∈ aux_sym_4831 D l, aux_sym_2804 D k f x ≤ 1) → ∀ x ∈ aux_sym_4831 D l, AuxNs5263 D Z x →
    ∃ x' ∈ aux_sym_4831 D l, AuxNs5263 D ((Y + 2) ^ A 892 R) x' ∧ aux_sym_2804 D k f x ≤ (Y + Z + 2) ^ (A 892 R * k) * aux_sym_2804 D k f x'

theorem aux_sym_3714 (nd : AuxNs915.aux_sym_3402) (aux_sym_6833 : AuxNs915.aux_sym_1629) (aux_sym_3555 : aux_sym_9078.N.aux_sym_7693) (aux_sym_1247 : aux_sym_9078.AuxNs459) : submoduleDef_23 := by
  intro D₀ y₀ s P₀ n R h l ay sq s₀ m c i w D ι Y t s₁ l' aux_sym_10091 e c' u α a e' v Z k f
  have b := h.1
  have : aux_sym_2733 (aux_sym_10768 b) D.n 0 := ⟨l'.trans l⟩
  obtain ⟨P₁, i₁, r₁⟩ := AuxNs6554.aux_sym_4779 (F := A 9) ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩ D₀ y₀ (aux_sym_1372 s) P₀ R b ⟨h.2.1.1, fun i j k => by
    simpa [ad, Pi.single_apply] using h.2.1.2 i j k⟩ ay (fun j => K.P.aux_sym_2284 (Rat.castHom ℝ) (sq j.1 j.2.1)) m i w
  rw [show aux_sym_8270 (A 9) R = A 891 R from (congrFun (Function.iterate_mul (ack 6) 9 99) R).symm] at r₁
  obtain ⟨P₂, i₂, r₂⟩ := AuxNs755.aux_sym_5809 D₀ D ι Y Y _ y₀ s t P₁ s₀ s₁ aux_sym_10091 m e c c' i₁ r₁
  obtain ⟨i₃, r₃⟩ := AuxNs755.aux_lem_32139 D _ _ _ u P₂ α a e' i₂ r₂
  have dt := aux_sym_10091.2.2.2.2.1
  exact nd D _ u _ (A 891 R) _ _ Y Z k (aux_sym_3979 D.n) f (aux_sym_6833 _ _ (aux_sym_5 (aux_sym_10768 b) _ 891)) (Nat.cast_le.2 (by
    unfold aux_sym_3979 aux_sym_9078.N.aux_sym_27; exact aux_sym_5 (aux_sym_10768 b) _ 891)) (aux_sym_9945 aux_sym_3555 aux_sym_1247 _) (aux_sym_5 (aux_sym_10768 b) _ 891) (aux_sym_7989 _ D Y le_rfl s₁ dt) s₁ dt v i₃ r₃
    ((aux_le_lem_10473 (AuxNs4961.aux_sym_2745 b (by omega))).trans_eq (congrArg _ AuxNs4961.aux_eq_lem_6854))

theorem aux_eq_lem_12963 {n : ℕ} : aux_sym_1372 (1 : aux_sym_5046 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
variable (h : submoduleDef_23) {D₀ : AuxStruct54} {n R : ℕ} (a : aux_sym_2788 D₀ R) (l : n ≤ R)
include h a l
theorem aux_lem_5152 (s₀ : auxDef_194 D₀) (D : AuxStruct54) (ι) (X Z k : ℕ) (f) (s : auxDef_194 D) (l' : D.n ≤ n) (aux_sym_10091 : aux_sym_8415 D₀ D ι X X) (aux_sym_5270 : 0 < k) (m : f ∈ D.aux_sym_4913)
    (b : ∀ y ∈ D.X, aux_sym_2804 D k f y ≤ 1) (x) (t : AuxNs5263 D Z x) :
    ∃ y, AuxNs5263 D ((X + 2) ^ A 892 R) y ∧ aux_sym_2804 D k f x ≤ (X + Z + 2) ^ (A 892 R * k) * aux_sym_2804 D k f y := by
  have aux_sym_3129 : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have aux_sym_1524 : N.AuxNs120 D (1 : aux_sym_5046 D.n ℝ) := ⟨by simp, by simp⟩
  refine (h D₀ D₀.y₀ 1 1 n R a l a.2.2 (fun i j => aux_sym_10314.aux_lem_24355 ?_) s₀ aux_sym_3129 (by simp) ⟨fun z => s₀.1 (by rw [← one_mulVec D₀.y₀, z, zero_mulVec]),
    mul_one _, by simp⟩ (fun W k => J.aux_lem_17079 W fun x m => ⟨(k x m).2.1, fun v p => (k x m).2.2 v p (by rw [aux_eq_lem_12963, one_mulVec])⟩) D ι X 1 s l' aux_sym_10091
    (by simp) (by simp) 1 1 aux_sym_1524 (by rw [aux_eq_lem_12963]) ⟨⟨aux_sym_1524, by simp⟩, mul_one _, one_mulVec _, by rw [one_mulVec]; exact aux_sym_10091.2.2.2.1 _ aux_sym_3129⟩ Z k f aux_sym_5270 m.1
    (fun y m => b y m.1) x ⟨t.1, one_mulVec x⟩ t).imp fun _ => And.right
  have : 1 ≤ R := le_trans (by norm_num) a.1
  rw [one_apply]
  split_ifs
  exacts [⟨this, this⟩, ⟨R.zero_le, this⟩]
theorem aux_sym_4037 (aux_sym_10091 : aux_sym_6529.submoduleDef_12) (hk : aux_sym_6529.auxDef_5151) {y₀ t₀} (c : aux_sym_10278.AuxNs200 D₀ y₀ t₀) (ay : auxDef_6426 ℝ R y₀) (sq : ∀ i, AuxNs4330 R (t₀ i)) (D : AuxStruct54) (ι X t) (s : auxDef_194 D)
    (l' : D.n ≤ n) (b : aux_sym_8415 D₀ D ι X X) (e : W.aux_sym_2678 D ι t₀ t) (i : Fin 2) : aux_sym_6529.complexDef_36 (A 892 R) D X t i := by
  intro B Z k f aux_sym_5270 hf u aux_sym_4565 x m aux_sym_2926 aux_sym_5344
  obtain ⟨_, _, -, hB⟩ := aux_sym_10091 D₀ y₀ t₀ c n
  obtain ⟨_, hH⟩ := hk n
  obtain ⟨-, -, ty, -, q⟩ := (hB D ι X t s l' b e).2.2.2 i
  obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := q B u aux_sym_4565
  obtain ⟨α, ⟨-, g, -⟩, eα⟩ := aux_sym_4565
  have aux_sym_5026 : aux_sym_10665.aux_sym_4497 D (aux_sym_1372 α) := connectedComponentIn_subset {g : aux_sym_5046 D.n ℝ | aux_sym_10665.aux_sym_4497 D g} 1 g
  have h_step_23929 : aux_sym_1372 u * aux_sym_1372 α = aux_sym_1372 α * aux_sym_1372 (t i) := by rw [← aux_sym_6529.aux_eq_lem_2114, ← aux_sym_6529.aux_eq_lem_2114, eα]
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := c.nd i
  exact h D₀ y₀ (t₀ i) P n R a l ay (sq i) c.aux_sym_10990.1 c.aux_sym_10990.2.2.2 (c.inv i).2.2.1 ⟨p2, aux_sym_838, aux_sym_6529.eq_of_submodule_lem_55 D₀ P p1⟩ aux_sym_2364 D ι X (t i) s l' b
    (e i).1 (e i).2 _ _ aux_sym_5026.1 h_step_23929 ⟨(hH D X l' s b.2.2.2.2.1 _ u 0 0 u1 aux_sym_10939).1, by rw [← aux_sym_6529.aux_eq_lem_2114, aux_sym_8753, aux_eq_lem_12963], by
      rw [mulVec_mulVec, h_step_23929, ← mulVec_mulVec]; exact congrArg _ ty, aux_sym_5026.2 _ (b.2.2.2.1 _ c.aux_sym_10990.2.2.2)⟩ Z k f aux_sym_5270 hf aux_sym_2926 x m aux_sym_5344

end aux_sym_4729.W.AuxNs525
