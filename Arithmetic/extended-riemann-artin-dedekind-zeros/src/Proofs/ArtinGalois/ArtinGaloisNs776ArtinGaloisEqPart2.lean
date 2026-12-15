module

public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

theorem artin_galois_eq_lem_7180 (F : E.ArtinGaloisNs662) {k IsCoreArithmeticLePred110 : ℕ} (hk : k < F.r) (h_le_hyp_916 : IsCoreArithmeticLePred110 = k ∨ IsCoreArithmeticLePred110 = k + 1) :
    coreArithmeticDef_1216 F IsCoreArithmeticLePred110 = core_arithmetic_prop_lem_1546 Finset.univ fun α : Option (Spec k F.S.r ⊕ Unit) =>
      E.ℛ.matrix_linear_exists_lem_470 (F.e (nat_deg_exists_lem_2 k F.S.r α)) (F.S.N (nat_deg_exists_lem_2 k F.S.r α)) (artinGaloisDef_864 F IsCoreArithmeticLePred110 (nat_deg_exists_lem_2 k F.S.r α)) := by
  classical
  have hR : F.S.r = F.r := F.r_eq
  have h_le_hyp_14672 : k < F.S.r := by omega
  have h_le_hyp_11834 : IsCoreArithmeticLePred110 ≤ F.S.r := by rcases h_le_hyp_916 with rfl | rfl <;> omega
  let g : ℕ → E.w.W.M.F := fun n => E.ℛ.matrix_linear_exists_lem_470 (F.e n) (F.S.N n) (artinGaloisDef_864 F IsCoreArithmeticLePred110 n)
  let u : Fin (F.S.r + 1) → E.w.W.M.F := fun n => g n
  let idx : Fin IsCoreArithmeticLePred110 ⊕ Fin (F.S.r + 1 - IsCoreArithmeticLePred110) → ℕ := fun α =>
    Sum.elim (fun i : Fin IsCoreArithmeticLePred110 => (i : ℕ)) (fun i : Fin (F.S.r + 1 - IsCoreArithmeticLePred110) => IsCoreArithmeticLePred110 + (i : ℕ)) α
  let Γ : Fin IsCoreArithmeticLePred110 ⊕ Fin (F.S.r + 1 - IsCoreArithmeticLePred110) → Type := fun α => convexMeasureDef_696 E.w.D (F.S.N (idx α))
  let Z : ∀ α, towerBound → Γ α := fun α => artinGaloisDef_864 F IsCoreArithmeticLePred110 (idx α)
  have hU := F.X.matrix_linear_eq_of_zmod_lem_106 IsCoreArithmeticLePred110 h_le_hyp_11834
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (Equiv.prodAssoc _ _ _).symm
  have h2 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h1
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω := by
    have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h2 (Equiv.sumPiEquivProdPi Γ).symm
    convert h3 using 2 with ω
    funext α
    rcases α with i | i
    · have hi : (i : ℕ) < IsCoreArithmeticLePred110 := i.isLt
      show artinGaloisDef_864 F IsCoreArithmeticLePred110 (i : ℕ) ω = F.X.X' (i : ℕ) ω
      simp [artinGaloisDef_864, hi]
    · have hi : ¬ IsCoreArithmeticLePred110 + (i : ℕ) < IsCoreArithmeticLePred110 := by omega
      show artinGaloisDef_864 F IsCoreArithmeticLePred110 (IsCoreArithmeticLePred110 + (i : ℕ)) ω = F.X.X (IsCoreArithmeticLePred110 + (i : ℕ)) ω
      simp [artinGaloisDef_864, hi]
  obtain ⟨h_step_hyp_21332, h_step_hyp_14122⟩ := convex_measure_iff_lem_316.mp IsConvexMeasureExistsPred82
  have hidx : ∀ α, idx α ≤ F.S.r := by
    intro α; rcases α with i | i
    · have := i.isLt; show (i : ℕ) ≤ F.S.r; omega
    · have := i.isLt; show IsCoreArithmeticLePred110 + (i : ℕ) ≤ F.S.r; omega
  have matrix_linear_exists_lem_288 : ∀ α, ConvexMeasureConeNs14 (g (idx α)) ∧ ConvexMeasureConeNs2 (Z α) (g (idx α)) := by
    intro α
    have ht : ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e (idx α)) :=
      ⟨le_trans F.prop_fld_1336 F.combinatorics_graph_le_lem_680, F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, convex_measure_le_lem_2688 F (idx α)⟩
    have ha : ArtinDedekindLSeries.ConvexMeasureNs1540 E.w E.sc F.m' (F.S.N (idx α)) := F.adm _ (by have := hidx α; omega)
    exact ⟨E.ℛ.coreArithmeticDef_824 (Z α) ht ha (h_step_hyp_21332 α), E.ℛ.fix (Z α) ht ha (h_step_hyp_21332 α)⟩
  have : E.w.W.IsDense := E.w.toExt.artin_galois_eq_lem_1964
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 h_step_hyp_14122 matrix_linear_exists_lem_288
  have hu : ∀ n, u n ∈ K := by
    intro n
    by_cases hn : (n : ℕ) < IsCoreArithmeticLePred110
    · exact hmem (.inl ⟨n, hn⟩)
    · obtain ⟨j, hj⟩ : ∃ j, (n : ℕ) = IsCoreArithmeticLePred110 + j := ⟨n - IsCoreArithmeticLePred110, by omega⟩
      have hj' : j < F.S.r + 1 - IsCoreArithmeticLePred110 := by have := n.isLt; omega
      have := hmem (.inr ⟨j, hj'⟩)
      simp only [u, hj]
      exact this
  have hF : ∀ t : Finset (Fin (F.S.r + 1)), MatrixLinearNs2036.ConvexMeasureFlatNs2 t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hcomp : ∀ {ι : Type} [DecidableEq ι] (e : ι → Fin (F.S.r + 1)) (s : Finset ι),
      (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → core_arithmetic_prop_lem_1546 s (fun i => u (e i)) = core_arithmetic_prop_lem_1546 (s.image e) u := by
    intro ι _ e s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro he
      have hF' : MatrixLinearNs2036.ConvexMeasureFlatNs2 (insert a s) (fun i => u (e i)) := ⟨K, hK, fun i _ => hu _⟩
      have matrix_linear_eq_zero_lem_1192 : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
      have h_dvd_hyp_70 : e a ∉ s.image e := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j hj h_ne_hyp_46
        exact ha ((he j (by simp [hj]) a (by simp) h_ne_hyp_46) ▸ hj)
      rw [hF'.matrix_linear_prop_lem_14 ha, Finset.image_insert, (hF _).matrix_linear_prop_lem_14 h_dvd_hyp_70, ih matrix_linear_eq_zero_lem_1192]
  have hL : coreArithmeticDef_1216 F IsCoreArithmeticLePred110 = core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r => u j.castSucc := rfl
  have hcs : ∀ i ∈ (Finset.univ : Finset (Fin F.S.r)), ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      Fin.castSucc i = Fin.castSucc j → i = j := fun i _ j _ h => Fin.castSucc_injective _ h
  have h_eq_hyp_4262 : (Finset.univ : Finset (Fin F.S.r)).image Fin.castSucc = Finset.univ.erase (Fin.last F.S.r) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j, rfl⟩; exact Fin.castSucc_ne_last j
    · intro h; exact ⟨n.castPred h, Fin.castSucc_castPred n h⟩
  have hlast : u (Fin.last F.S.r) = 0 := by
    show E.ℛ.matrix_linear_exists_lem_470 (F.e F.S.r) (F.S.N F.S.r) (artinGaloisDef_864 F IsCoreArithmeticLePred110 F.S.r) = 0
    rw [convex_measure_eq_zero_lem_30 F (by omega)]
    exact E.ℛ.zero _ _
  have h_step_hyp_35236 : core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 (Finset.univ.erase (Fin.last F.S.r)) u := by
    rw [(hF _).erase (Finset.mem_univ (Fin.last F.S.r)), hlast, convex_measure_eq_lem_2438]
  let h_step_hyp_56036 : Option (Spec k F.S.r ⊕ Unit) → Fin (F.S.r + 1) := fun α =>
    ⟨nat_deg_exists_lem_2 k F.S.r α, by have := core_arithmetic_le_lem_4280 F hk α; omega⟩
  have h_inj_hyp_126 : ∀ a ∈ (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))), ∀ b ∈ Finset.univ,
      h_step_hyp_56036 a = h_step_hyp_56036 b → a = b := by
    intro a _ b _ hab
    have h : nat_deg_exists_lem_2 k F.S.r a = nat_deg_exists_lem_2 k F.S.r b := congrArg Fin.val hab
    rcases a with _ | ((i | i) | ⟨⟩) <;> rcases b with _ | ((j | j) | ⟨⟩) <;> simp only [nat_deg_exists_lem_2] at h <;>
      (try have := i.isLt) <;> (try have := j.isLt) <;>
      first | rfl | omega | (congr 2; congr 1; exact Fin.ext (by omega))
  have h_eq_hyp_3924 : (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))).image h_step_hyp_56036 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hn := n.isLt
    rcases lt_trichotomy (n : ℕ) k with h | h | h
    · exact ⟨some (.inl (.inl ⟨n, h⟩)), Fin.ext rfl⟩
    · exact ⟨none, Fin.ext (by simp [h_step_hyp_56036, nat_deg_exists_lem_2, h])⟩
    · by_cases h1 : (n : ℕ) = k + 1
      · exact ⟨some (.inr ()), Fin.ext (by simp [h_step_hyp_56036, nat_deg_exists_lem_2, h1])⟩
      · exact ⟨some (.inl (.inr ⟨n - k - 2, by omega⟩)), Fin.ext (by simp [h_step_hyp_56036, nat_deg_exists_lem_2]; omega)⟩
  show coreArithmeticDef_1216 F IsCoreArithmeticLePred110 = core_arithmetic_prop_lem_1546 Finset.univ fun α => u (h_step_hyp_56036 α)
  rw [hcomp h_step_hyp_56036 Finset.univ h_inj_hyp_126, h_eq_hyp_3924, hL, hcomp Fin.castSucc Finset.univ hcs, h_eq_hyp_4262, ← h_step_hyp_35236]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776

end
