import Proofs.MvPolynomial.MvpolyPolyMatrix236
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.J
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.W (aux_decl_266 aux_decl_190 Int AuxNs292 auxDef_194 aux_sym_8415 auxDef_2239 AuxStruct50 AuxNs79 aux_sym_2804 AuxNs5263 aux_sym_995 aux_sym_4831 aux_sym_10481 aux_sym_3402 aux_sym_816 aux_sym_1372 matrixDef_334)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911)
open aux_sym_6671.N.MatrixDetNs5 (subalgebraComplexAnalyticDef_2)
open MvPolynomial (eval aeval IsHomogeneous)
open aux_sym_9078.aux_sym_3096
variable {D : AuxStruct54} {w k c δ Y : ℕ} {s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ} {f g : aux_sym_3583 D.n ℝ → ℂ} {Γ : Subgroup (aux_sym_5527 D.n)}
section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (aux_sym_1633 D) B] [IsScalarTower ℂ (aux_sym_1633 D) B] [Algebra.IsIntegral (aux_sym_1633 D) B]
  [FaithfulSMul (aux_sym_1633 D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (aux_sym_1633 D) B Q) = eval (t ^ w • s x) Q) (aux_sym_6643 : 0 < w)
  (aux_sym_7858 : ∀ k f, aux_sym_4509 D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : AuxNs5727 D Γ Y)
include e1 e2 aux_sym_6643 aux_sym_7858 l
end
theorem aux_lem_22844 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_4960 : aux_sym_7103.auxDef_3028) (aux_sym_10261 : auxDef_369) (bp : AuxNs858) (fs : aux_sym_6529.matrixComplexNormDef_4) (aux_sym_641 : AuxNs1509)
    (d0 : AuxNs553) (h0 : E.auxDef_6) : AuxNs6295 := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := aux_sym_641 n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := .aux_decl_157 <| show aux_sym_5800 _ from by pb
  refine ⟨e, fun D ι X Γ Y k j f aux_sym_2891 hn aux_sym_10091 l a li => ?_⟩
  obtain ⟨w, r, aux_sym_6643, aux_sym_3055, z, f₁, b₁⟩ := H₁ D X hn aux_sym_2891 aux_sym_10091.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, aux_sym_7098, aux_sym_9858⟩ := complex_lt_of_norm_lem lv fs three_pos dvd_rfl aux_sym_6643 f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, aux_sym_7858⟩ := alg_hom_complex_eq_lem_10 aux_sym_10256 aux_sym_6643 (fun i => (s1 i).1) s2
  replace aux_sym_7858 := fun k f (q : aux_sym_4509 D Γ 1 k f) => aux_sym_7858 k f (aux_iff_lem_1079.1 q).1 (aux_sym_7098 Γ Y k _ l (aux_lem_21709 q w))
  have dg := fun f => @poly_le_of_complex_finset_lem D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 aux_sym_6643 aux_sym_7858 l lv cn aux_sym_1771 aux_sym_10261 aux_sym_4960 s1 (aux_sym_347 e1 e2 aux_sym_6643 aux_sym_7858 l (c := c₂) (fun y m =>
    (H₂ D X hn aux_sym_2891 aux_sym_10091.2.2.2.2.1 3 w s three_pos dvd_rfl aux_sym_6643 s1 (fun k f => aux_sym_9858 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((aux_sym_10006 D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => poly_complex_ne_zero_of_lin_indep_lem s1 (fun k j f => H₃ D ι X k j f aux_sym_2891 hn aux_sym_10091) rfl)
  have en : aux_decl_190 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | aux_sym_3336
  · exact Nat.zero_le _
  have a' : ∀ i, aux_sym_4509 D Γ 1 (w * k) fun x => f i x * f ⟨0, aux_sym_3336⟩ x ^ (w - 1) := fun i => by
    rw [aux_sym_8598 aux_sym_6643]; exact aux_lem_12812 (a i) (aux_lem_21709 (a _) _)
  choose b hb using fun i => aux_sym_7858 _ _ (a' i)
  have aux_sym_8738 : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, aux_sym_3336⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (aux_sym_8621 h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((aux_sym_4779 aux_sym_10256 _ (aux_iff_lem_1079.1 (sum_lem_197 a u)).1 _ (aux_iff_lem_1079.1 (aux_lem_21709 (a ⟨0, aux_sym_3336⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (aux_sym_8738 u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, aux_sym_3336⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (sum_lem_197 a' u) (aux_sym_8738 u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (aux_sym_3055.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, aux_sym_838⟩ := aux_sym_7098 Γ Y k _ l (sum_lem_197 a' u)
  have := e1 _ 0 fun x t => (aeval_eq_lem_122 (f := fun x => ∑ i, u i * (f i x * f ⟨0, aux_sym_3336⟩ x ^ (w - 1))) e2 (aux_sym_8738 u) P x t).trans
    ((aux_sym_5205 (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (aux_sym_838 x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩
end aux_sym_6671.aux_sym_10278.J
