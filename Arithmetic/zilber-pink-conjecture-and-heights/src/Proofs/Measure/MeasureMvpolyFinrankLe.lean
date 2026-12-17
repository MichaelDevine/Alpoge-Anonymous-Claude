import Proofs.WittVector.WittMvpolyMatrix32

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.E.aux_sym_5792
open aux_sym_3844 AuxStruct26
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AuxNs2746 dep)

private theorem mvpoly_card_le_of_finset_lem_5 {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ} (h : S.AuxStruct27 t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : aux_sym_9450.aux_sym_384 dep → AuxNs265 S.p) (T : Finset ι)
    (aux_sym_4717 : ∀ d (c : ℝ), c ≤ ∑ β ∈ aux_sym_325 dep T, (S.P.A + S.P.Δ - 3 - AuxNs5507.aux_sym_8177 S.p (aux_sym_10603 dep) S.aux_sym_4684 d β) →
      (S.m.a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : aux_sym_9450.aux_sym_87 dep}
    (ha : aux_sym_9450.aux_sym_10383 S.p (aux_sym_9450.aux_sym_5845 T) a ≤
      θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) {J : S.m.N.toAuxStruct26.subalgebraDef_25}
    (aux_sym_5952 : J ∈ aux_sym_9450.aux_sym_2433 S.p (aux_sym_7328 S.p) (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.aux_sym_4684 + β.1.2)) :
    (S.aux_decl_164 t).linearMapDef_4 (aux_sym_9450.val (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((aux_sym_325 dep T).card * S.P.A - θ)) := by
  rw [Sub.aux_eq_lem_2636, Sub.aux_eq_lem_2636]
  refine (Sub.aux_le_lem_3456 _ ((Sub.aux_le_lem_3456 J (S.mvpoly_le_lem_184 a t)).trans (S.aux_le_lem_5694 aux_sym_5952 _))).trans ?_
  refine S.m.a.G.aux_le_lem_7720 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine aux_sym_4717 _ _ ?_
  have aux_sym_805 : ∀ β ∈ aux_sym_325 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.aux_sym_8177 (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (AuxNs4360.aux_lt_lem_18 S) _)).2 (by exact_mod_cast hw β)
    linarith [AuxNs4360.aux_eq_lem_12129 S d w β, (AuxNs4360.aux_le_lem_2363 h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum aux_sym_805)
  rw [← hs, AuxNs4360.sum_lem_42] at ha
  simp only [← AuxNs4360.of_finset_lem_210, AuxNs4360.sum_eq_of_finset_lem_158] at ha
  have card : ((aux_sym_325 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.aux_le_lem_3918]) (by linarith [S.aux_le_lem_3918])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem linear_map_card_le_of_finset_lem_2 {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ} (h : S.AuxStruct27 t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : aux_sym_9450.aux_sym_384 dep → AuxNs265 S.p} {e : aux_sym_9450.AuxStruct4 (aux_sym_7932 S.p) dep}
    (T : Finset ι) (θ : ℝ) (aux_sym_6778 : aux_decl_827 S.aux_sym_4684 S.m.a.T S.h.ϱ e x)
    (aux_sym_4717 : ∀ d (c : ℝ), c ≤ ∑ β ∈ aux_sym_325 dep T, (S.P.A + S.P.Δ - 3 - AuxNs5507.aux_sym_8177 S.p (aux_sym_10603 dep) S.aux_sym_4684 d β) →
      (S.m.a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 S.m.a.T x) ≤ S.m.lift (Y c)) :
    (aux_sym_9450.submoduleDef_87 S.p dep (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5845 T)
        (θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)).map (LinearMap.mulLeft (aux_sym_7328 S.p) e) ≤
      AuxNs4360.aux_sym_10976 S t (S.m.lift (S.X.M S.P ⊓ Y ((aux_sym_325 dep T).card * S.P.A - θ) ⊔ S.X.AuxStruct4 S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (AuxNs4360.mvpoly_le_of_submodule_lem fun a ha => ?_)
  obtain ⟨J, aux_sym_5952, err⟩ := aux_sym_6778
  have main := (mvpoly_card_le_of_finset_lem_5 S h x T aux_sym_4717 ha aux_sym_5952).trans (AuxNs4360.aux_le_lem_5301 _)
  have small := (AuxNs4360.aux_sym_6813 err ((S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((aux_sym_325 dep T).card * S.P.A - θ) ⊔ S.X.AuxStruct4 S.P))
  rw [← Sub.aux_eq_lem_2636] at small
  have total := (Sub.aux_le_lem_6401 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem card_le_of_finset_lem_24 {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ} (h : S.AuxStruct27 t C₀) {y : ι → AuxNs265 S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : FinsetSumStruct4 S y T Y) (θ : ℝ) :
    S.aux_decl_364 t (aux_sym_9450.aux_decl_558 S.p dep (aux_sym_7932 S.p) S.P.N (aux_sym_9450.submoduleComapDef dep (aux_sym_7932 S.p) y (aux_sym_9450.aux_sym_5845 T)
        (θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ))) ≤
      S.aux_sym_7112 t (S.X.M S.P ⊓ Y ((aux_sym_325 dep T).card * S.P.A - θ) ⊔ S.X.AuxStruct4 S.P) := by
  obtain ⟨x, e, aux_sym_10041, tr, mv⟩ := hY.move
  rw [← aux_sym_10041.2 _ S.aux_le_lem_3434]
  refine aux_lem_20460.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.aux_sym_1046 h φ le_sup_right (linear_map_card_le_of_finset_lem_2 S h T θ tr mv hφ)

private theorem le_of_finset_lem_87 {y : ι → AuxNs265 S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : FinsetSumStruct4 S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    aux_sym_9450.aux_decl_558 S.p dep (aux_sym_7932 S.p) S.P.N (aux_sym_9450.submoduleComapDef dep (aux_sym_7932 S.p) y (aux_sym_9450.aux_sym_5845 T) θ) ≤
      aux_sym_9450.aux_decl_558 S.p dep (aux_sym_7932 S.p) S.P.N (aux_sym_9450.submoduleComapDef dep (aux_sym_7932 S.p) y (aux_sym_9450.aux_sym_5845 T) θ') := by
  obtain ⟨x, e, aux_sym_10041, -⟩ := hY.move
  rw [← aux_sym_10041.2 _ S.aux_le_lem_3434, ← aux_sym_10041.2 _ S.aux_le_lem_3434]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem finrank_of_finset_lem (y : ι → AuxNs265 S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_decl_558 S.p dep (aux_sym_7932 S.p) S.P.N
        (aux_sym_9450.submoduleComapDef dep (aux_sym_7932 S.p) y (aux_sym_9450.aux_sym_5845 T) θ)) : ℝ) =
      AuxNs4360.aux_sym_4293 S (fun β => aux_sym_4076 (aux_sym_325 dep T) β) θ := by
  rw [aux_sym_9450.finrank_le_lem_16, AuxNs4360.aux_sym_4293]
  simp only [AuxNs4360.of_finset_lem_210]
  exact congrArg (fun s : Set (aux_sym_9450.aux_sym_87 dep) => (s.ncard : ℝ))
    (Set.ext fun a => (AuxNs4360.aux_lem_8533 S _ θ a).symm)

private theorem card_le_of_finset_lem_31 {y : ι → AuxNs265 S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : FinsetSumStruct4 S y T Y)
    (θ : ℝ) : aux_sym_6360 (S.X.M S.P ⊓ Y ((aux_sym_325 dep T).card * S.P.A - θ) ⊔ S.X.AuxStruct4 S.P) - aux_sym_6360 (S.X.AuxStruct4 S.P) ≤
      (aux_sym_8265 (aux_sym_10603 dep) S.κ).real (S.P.auxDef_858 (aux_sym_8954 (fun β => aux_sym_4076 (aux_sym_325 dep T) β)
        (θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact AuxNs4360.card_le_of_finset_lem_27 S.X S.P (by linarith [S.aux_le_lem_3918]) _ _ θ

theorem aux_lem_16962 : auxDef_1438 := by
  intro h_step_8558 h_step_31355 aux_sym_5614 ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := AuxNs4360.of_finset_lem_172 hT
  have wide : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * 1 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ with h_step_23956
  set Z := S.X.M S.P ⊓ Y ((aux_sym_325 dep T).card * S.P.A - θ) ⊔ S.X.AuxStruct4 S.P with aux_sym_5944
  set b := fun c : ℝ => aux_sym_9450.aux_decl_558 S.p dep (aux_sym_7932 S.p) S.P.N
    (aux_sym_9450.submoduleComapDef dep (aux_sym_7932 S.p) y (aux_sym_9450.aux_sym_5845 T) c) with hb
  have below : S.aux_decl_364 t (b θ') ≤ S.aux_sym_7112 t Z := card_le_of_finset_lem_24 S h hY θ
  have h_step_36613 : S.aux_decl_364 t (b θ') ≤ S.aux_decl_364 t (b θ) :=
    AuxNs4360.le_of_submodule_lem_18 S t (le_of_finset_lem_87 S hY (show θ' ≤ θ by linarith))
  have aux_sym_9805 := AuxStruct315.aux_le_lem_7107 (S.aux_sym_7112 t Z) (S.aux_decl_364 t (b θ')) (S.aux_decl_364 t (b θ))
  rw [AuxStruct315.aux_eq_lem_10867 _ (S.aux_decl_364 t (b θ')), AuxStruct315.aux_eq_lem_3923 below, AuxStruct315.aux_eq_lem_3923 h_step_36613] at aux_sym_9805
  simp only [aux_eq_lem_4150, AuxNs4360.finrank_eq_lem_38, hb, finrank_of_finset_lem] at aux_sym_9805
  have len := (abs_le.1 (h_step_8558 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.aux_le_lem_3287))).2
  have aux_sym_2394 := card_le_of_finset_lem_31 S hY θ
  have flat := (abs_le.1 (AuxNs4360.aux_le_lem_1186 S (fun β => aux_sym_4076 (aux_sym_325 dep T) β)
    (θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ))).2
  have cut := (AuxNs4360.aux_le_lem_4711 S _ (c := θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (h_step_31355 dep S _ θ' hτ)
  have low := AuxNs4360.aux_le_lem_6972 h hτ θ'
  have high := aux_sym_5614 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : auxDef_324 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P = auxDef_5326 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P +
      20 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * S.P.ε * S.X.aux_sym_7933 S.P + auxDef_611 (aux_sym_5 dep) * S.P.ε * S.X.aux_sym_7933 S.P +
      auxDef_10824 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P + 2 * (2 * |C₀| * S.P.ε * S.X.aux_sym_7933 S.P) := by
    simp only [auxDef_324, aux_sym_5167.E.aux_sym_5792.aux_sym_5]; ring
  show _ ≤ auxDef_324 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P
  rw [split]
  linarith

end aux_sym_5167.aux_sym_10058
