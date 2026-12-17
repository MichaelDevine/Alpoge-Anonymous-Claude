import Proofs.Derivation.DerivationMvpolyPoly4
import Proofs.WittVector.WittMvpolyPoly22
import Proofs.WittVector.WittMvpolyPolyEq6
import Proofs.Derivation.DerivationMvpolySubmoduleEqZero
import Proofs.WittVector.WittMvpolyMatrixMem4
import Proofs.MvPolynomial.MvpolyPolyMatrixIff

noncomputable section
namespace aux_sym_5167.D
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

theorem aux_le_lem_8013 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * aux_sym_4230 a N * (a * N * (N - 1)) + 3 * aux_decl_457 a N + 2 + (aux_sym_4230 a N * (a * N * (N - 1)) + aux_decl_457 a N) ≤ aux_sym_1615 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  simp only [aux_sym_4230, aux_decl_457, aux_sym_1615, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    have : 1 ≤ a * (M + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) := Nat.le_mul_of_pos_right _ this
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  have h2 : a * M ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * M ≤ a * (M + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := h1
  nlinarith [h1, h2]

theorem mvpoly_aeval_lem_5 {K : Type} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    mvpolyAlgHomDef_21 K (mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval ![MvPolynomial.X (aux_sym_1184 0 0), MvPolynomial.X (aux_sym_1184 2 0)] f := by
  have h : (mvpolyAlgHomDef_21 K).comp ((mvpolyAlgHomDef_11 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval ![MvPolynomial.X (aux_sym_1184 0 0), MvPolynomial.X (aux_sym_1184 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [mvpolyAlgHomDef_21, mvpolyAlgHomDef_11, auxDef_9292]
  exact DFunLike.congr_fun h f

theorem of_coeff_lem_11 (hW : wittMvpolyPrimeDef_29) (hP : mvpolyIdealPrimeDef_4) (hF : wittMvpolySubmoduleDef_29)
    (hR : ∀ (K : Type) [Field K] (a N w : ℕ) (G H : (AuxStruct153 K)[X]), AuxNs781 a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (aux_sym_81 G H).IsHomogeneous (N * w)) : auxDef_5593 := by
  intro h0 _ _ _ _ _ h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_46785 h_step_11541 h_step_41542 a N p _ hp G m0 ζ α β lam hG hD aux_sym_3145 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    unfold aux_sym_1615 aux_decl_457 aux_sym_4230
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)), Nat.zero_le (a ^ 2 * N ^ 4)]
  obtain ⟨hhom, aux_sym_1276, h_step_13798, h_step_3600, aux_sym_398, aux_sym_6647, aux_sym_8921, h_step_36098⟩ := hW p (aux_sym_7932 p) a N G m0 ζ hG
  obtain ⟨C0, aux_sym_9176, hc0, hc1, h_step_21744⟩ := h7 p (aux_sym_7932 p) a (a * N) (mvpolyEvalDef_53 G) hhom
  have h_step_51950 : Lift p (aux_sym_7932 p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, aux_sym_3145, aux_sym_9176, hc1, h_step_21744⟩
  obtain ⟨b, h_step_43811⟩ := h_step_21241 p (aux_sym_7932 p) a N G C0 h_step_51950
  have h_step_33472 : (aux_sym_81 (G.map (MvPolynomial.map aux_decl_983)) (derivative (G.map (MvPolynomial.map aux_decl_983)))).IsHomogeneous
      (a * N * (N - 1)) := by
    have h := hR (aux_sym_7932 p) a N (a * (N - 1)) _ _ hD.form (coeff_lem_31 hD.form)
      (coeff_eq_zero_lem_60 hD.form)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at h
  have h_step_30850 : MvPolynomial.eval (wittCoeffDef_4 ζ) (mvpolyAlgHomDef_11 (aux_sym_7932 p) (mvpolyEvalDef_53 (G.map (MvPolynomial.map aux_decl_983)))) = 0 := by
    have h := aux_sym_6647 (hrel 0) 0 (by norm_num)
    unfold aux_sym_3521 at h
    rwa [hc0, aux_sym_1276] at h
  have aux_sym_6200 := aux_sym_6647 (hrel 0) 1 (by norm_num)
  have hx' : wittCoeffDef_4 ζ (0, 0) ≠ 0 := hx
  have h_step_49070 : MvPolynomial.eval ![wittCoeffDef_4 ζ (0, 0), wittCoeffDef_4 ζ (2, 0)]
      (aux_sym_81 (G.map (MvPolynomial.map aux_decl_983)) (derivative (G.map (MvPolynomial.map aux_decl_983)))) ≠ 0 := hΔ
  obtain ⟨h_step_45783, h_step_41195, h_step_26697, h_step_37415, aux_sym_2202⟩ := aux_lem_29844 p (aux_sym_7932 p) a N G C0 b (wittCoeffDef_4 ζ) h_step_51950 hhom h_step_43811 h_step_33472
  obtain ⟨hat, h_step_5920, hg⟩ := aux_sym_2202 h_step_30850 hx' h_step_49070
  obtain ⟨q, qs, aux_sym_626, R, R', h_step_10557, h_step_50624, aux_sym_8036⟩ := h5 (aux_sym_7932 p) p a N _ b _ _ h_step_43811 h12 _ _
    (MvPolynomial.eval (wittCoeffDef_4 ζ) (AuxNs475 p) / wittCoeffDef_4 ζ (0, 0) ^ (2 * p)) hat h_step_5920
  have h_step_31674 : aux_sym_10453 p a N 0 R R' :=
    ⟨(h0 (aux_sym_7932 p) a).2.2.1 _ _ _ (by omega) h_step_50624.1, (h0 (aux_sym_7932 p) a).2.2.1 _ _ _ (by omega) h_step_50624.2⟩
  obtain ⟨q', h_step_52909, h_step_31508, h_step_44004, hq', h_step_15116, h_step_44289⟩ := aux_sym_10106 (aux_sym_7932 p) p a N _ b _ _ h_step_43811 h12 q qs aux_sym_626 R R' h_step_10557 h_step_31674
  obtain ⟨h_step_14648, h_step_56023, h_step_29721⟩ := h_step_256 p (aux_sym_7932 p) a N G C0 b h_step_51950 h12 h_step_43811 q' h_step_52909 h_step_31508 R R' h_step_44004 h_step_50624 hq' h_step_15116 h_step_44289
  have h_step_42869 := h_step_29721 (wittCoeffDef_4 ζ) h_step_30850 aux_sym_6200 hx' h_step_49070 aux_sym_8036
  have hg0 : derivationMvpolyDef_4 p (aux_sym_7932 p) (mvpolyAlgHomDef_11 (aux_sym_7932 p) (mvpolyEvalDef_53 (G.map (MvPolynomial.map aux_decl_983)))) ≠ 0 := by
    intro h; apply hg; rw [h, map_zero]
  obtain ⟨P, A, aux_sym_5432, aux_sym_10280, h_step_35345, h_step_54824, h_step_44488, hA, h_step_4308, aux_sym_4735⟩ := hP p (aux_sym_7932 p) a N (a * N * (N - 1)) _ (aux_sym_3521 p (aux_sym_7932 p) G 1)
    (aux_sym_3382 p a N q' h_step_52909 h_step_31508) _ h_step_42554 h_step_46785 h_step_11541 ha (by omega) hg0 h_step_45783 h_step_41195 h_step_26697 h_step_37415 h_step_14648 h_step_33472 h_step_56023
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_step_38688 := aux_sym_8921 ha _ P h_step_35345
  have aux_sym_1930 : ((p * aux_decl_457 a N : ℕ) : ℝ) / p = aux_decl_457 a N := by
    push_cast; field_simp
  rw [aux_sym_1930] at h_step_38688
  have h_step_26664 : ∀ (e : ℕ) (E : aux_sym_1455 (aux_sym_7932 p)), E.IsWeightedHomogeneous (aux_sym_2875 a p) e →
      e ≤ p * (aux_sym_4230 a N * (a * N * (N - 1)) + aux_decl_457 a N) →
      mvpolyAlgHomDef_21 (aux_sym_7932 p) E ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 ((aux_sym_4230 a N * (a * N * (N - 1)) + aux_decl_457 a N : ℕ) : ℝ) := by
    intro e E hE he
    refine aux_mem_lem_966 (aux_sym_8921 ha e E hE).2 ?_
    rw [div_le_iff₀ hp0]
    have : (e : ℝ) ≤ ((p * (aux_sym_4230 a N * (a * N * (N - 1)) + aux_decl_457 a N) : ℕ) : ℝ) := by exact_mod_cast he
    push_cast at this ⊢
    linarith
  have h_step_28236 : mvpolyAlgHomDef_21 (aux_sym_7932 p) (mvpolyAlgHomDef_11 (aux_sym_7932 p) (mvpolyEvalDef_53 (G.map (MvPolynomial.map aux_decl_983)))) =
      (wittMvpolyPrimeDef_32 p (aux_sym_7932 p) G m0 0).coeff 0 := by
    rw [← h_step_13798 0 (by norm_num)]
    unfold aux_sym_3521
    rw [hc0, aux_sym_1276]
  have heq := congrArg (mvpolyAlgHomDef_21 (aux_sym_7932 p)) h_step_44488
  simp only [map_mul, map_pow, map_add] at heq
  rw [mvpoly_aeval_lem_5, h_step_28236, h_step_13798 1 (by norm_num), pow_mul (mvpolyAlgHomDef_21 (aux_sym_7932 p) (MvPolynomial.X (0, 0))), ← h_step_36098] at heq
  have h_step_49331 := hF p (aux_sym_7932 p) (wittMvpolyPrimeDef_32 p (aux_sym_7932 p) G m0) (aux_decl_983 m0) _ (mvpolyAlgHomDef_21 _ P) (mvpolyAlgHomDef_21 _ A) (mvpolyAlgHomDef_21 _ aux_sym_5432) (mvpolyAlgHomDef_21 _ aux_sym_10280)
    (a * N * (N - 1)) (aux_sym_4230 a N) (aux_decl_457 a N) (aux_sym_4230 a N * (a * N * (N - 1)) + aux_decl_457 a N) (aux_sym_1615 a N) h_step_41542 hm h_step_3600 h_step_33472 aux_sym_3145
    h_step_38688.2 (h_step_26664 _ A hA (Nat.sub_le _ _)) (h_step_26664 _ aux_sym_5432 h_step_4308 (Nat.sub_le _ _)) (h_step_26664 _ aux_sym_10280 aux_sym_4735 (Nat.sub_le _ _)) heq
    (by unfold aux_sym_1615; omega) (aux_le_lem_8013 ha hN)
  refine ⟨mvpolyAlgHomDef_21 _ P, aux_mem_lem_966 h_step_38688.2 (by exact_mod_cast (by unfold aux_sym_1615; omega : aux_decl_457 a N ≤ aux_sym_1615 a N)), h_step_38688.1,
    h_step_49331, ?_⟩
  rw [aux_sym_398, h_step_54824 _ h_step_30850]
  exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_step_42869)

theorem aux_lem_18231 : auxDef_5593 :=
  of_coeff_lem_11 aux_lem_4211 aux_lem_33433 aux_lem_8824 fun _ _ _ _ _ _ _ hG hH h_step_47210 => of_coeff_lem_3 hG hH h_step_47210

end aux_sym_5167.D
