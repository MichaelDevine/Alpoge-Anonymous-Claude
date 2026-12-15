module
public import Proofs.SchemesCurves.MatrixLinearNs24MvpolyPolyIdeal

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

variable {B S R K C : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]

private theorem core_arithmetic_mem_lem_1046 [Algebra R K] (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ mvpolyPolyIdealDef_158 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem core_arithmetic_eq_lem_22060 [Algebra S K] {x : C → Sˣ} {y : C → Kˣ}
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (a c : C) :
    algebraMap S K ((x a * (x c)⁻¹ : Sˣ) : S) = ((y a * (y c)⁻¹ : Kˣ) : K) := by
  obtain rfl : y = fun a => Units.map (algebraMap S K : S →* K) (x a) :=
    funext fun a => Units.ext (hy a)
  rw [← map_inv, ← map_mul]
  rfl

private theorem core_arithmetic_eq_lem_24584 [Algebra R K] [Algebra S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) :
    mvpolyPolyIdealDef_158 R y c =
      Algebra.adjoin R (algebraMap S K '' Set.range fun a => ((x a * (x c)⁻¹ : Sˣ) : S)) := by
  rw [mvpolyPolyIdealDef_158, ← Set.range_comp]
  simp only [Function.comp_def, core_arithmetic_eq_lem_22060 hy]

private theorem core_arithmetic_mem_lem_578 [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) {v : S}
    (core_arithmetic_eq_lem_15176 : v ∈ mvpolyPolyIdealDef_158 B x c) : algebraMap S K v ∈ mvpolyPolyIdealDef_158 R y c := by
  rw [core_arithmetic_eq_lem_24584 hy]
  unfold mvpolyPolyIdealDef_158 at core_arithmetic_eq_lem_15176
  induction core_arithmetic_eq_lem_15176 using Algebra.adjoin_induction with
  | mem v core_arithmetic_eq_lem_15176 => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ core_arithmetic_eq_lem_15176)
  | algebraMap b =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B R K]
    exact Subalgebra.algebraMap_mem _ _
  | add v w _ _ core_arithmetic_eq_lem_15176 hw => rw [map_add]; exact add_mem core_arithmetic_eq_lem_15176 hw
  | mul v w _ _ core_arithmetic_eq_lem_15176 hw => rw [map_mul]; exact mul_mem core_arithmetic_eq_lem_15176 hw

private theorem core_arithmetic_eq_lem_8130 [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K]
    [Algebra.IsPushout B R S K] : Algebra.adjoin R (Set.range (algebraMap S K)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  refine (Algebra.IsPushout.out (R := B) (S := R) (R' := S) (S' := K)).inductionOn z
    (fun v => Algebra.subset_adjoin ⟨v, rfl⟩) (fun r _ hz => Subalgebra.smul_mem _ hz r)
    fun _ _ hz hw => add_mem hz hw

private theorem core_arithmetic_exists_lem_728 [Algebra B S] [Algebra R K] [Algebra S K]
    (h_eq_hyp_4880 : IsMatrixLinearExistsPred454) {x : C → Sˣ} {y : C → Kˣ} {o : C} (hxo : x o = 1)
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c c' : C) (v : S)
    (core_arithmetic_eq_lem_15176 : v ∈ mvpolyPolyIdealDef_158 B x c) :
    ∃ τ ∈ mvpolyPolyIdealDef_158 B x c', τ * v ∈ mvpolyPolyIdealDef_158 B x c' ∧
      ∃ θ ∈ mvpolyPolyIdealDef_158 R y c ⊔ mvpolyPolyIdealDef_158 R y c', θ * algebraMap S K τ = 1 := by
  obtain ⟨N, hN⟩ := (h_eq_hyp_4880 B S C x o hxo).2 c c' v core_arithmetic_eq_lem_15176
  refine ⟨_, pow_mem (core_arithmetic_mem_lem_1046 x c c') N, hN, ((y c' * (y c)⁻¹ : Kˣ) : K) ^ N,
    Algebra.mem_sup_left (pow_mem (core_arithmetic_mem_lem_1046 y c' c) N), ?_⟩
  rw [map_pow, core_arithmetic_eq_lem_22060 hy, ← mul_pow, ← Units.val_mul,
    show y c' * (y c)⁻¹ * (y c * (y c')⁻¹) = 1 by group, Units.val_one, one_pow]

theorem core_arithmetic_eq_lem_1876 : IsSchemesCurvesEqPred58 := by
  intro hsplit h_eq_hyp_4880 diff_deriv_eq_lem_12 hframe B S R K C _ _ _ _ _ _ _ _ _ _ _ _ _ _ g n n' 𝔞 x y o e hn hxo
    hy hadj hsmooth h_step_hyp_27416 h_sum_hyp_218 hinj h_step_hyp_46074 h_mem_hyp_1406
  have hyo : y o = 1 := Units.ext (by rw [hy, hxo, Units.val_one, map_one, Units.val_one])
  obtain ⟨D, h_step_hyp_50248, h_step_hyp_16634, h_witt_le_hyp⟩ := hframe B S g e
  choose F hF h_step_hyp_48506 using fun a => diff_deriv_eq_lem_12 B S R K (D a)
  refine ⟨{
    base := algebraMap B R
    red := algebraMap S K
    artin_galois_eq_lem_5758 := fun b =>
      (IsScalarTower.algebraMap_apply B S K b).symm.trans (IsScalarTower.algebraMap_apply B R K b)
    injective := hinj
    prop_fld_456 := core_arithmetic_eq_lem_8130 (B := B)
    lt := hn
    matrixLinearDef_612 := mvpolyPolyIdealDef_158 B x
    artin_galois_eq_lem_7100 := mvpolyPolyIdealDef_158 R y
    overlap := fun c c' => mvpolyPolyIdealDef_158 R y c ⊔ mvpolyPolyIdealDef_158 R y c'
    pole := fun c => ((y c)⁻¹ : Kˣ)
    origin := o
    polynomial_rings_mem_lem_22 := fun c => by
      simpa [hyo] using core_arithmetic_mem_lem_1046 (R := R) y o c
    val_fld_4888 := by simp [hyo]
    prop_fld_2044 := fun c _ core_arithmetic_eq_lem_15176 => core_arithmetic_mem_lem_578 hy c core_arithmetic_eq_lem_15176
    prop_fld_320 := fun _ _ => le_sup_left
    prop_fld_1638 := fun _ _ => le_sup_right
    exists_unit := (h_eq_hyp_4880 B S C x o hxo).1 hadj
    prop_fld_1754 := core_arithmetic_exists_lem_728 h_eq_hyp_4880 hxo hy
    smooth := hsmooth
    val_fld_3152 := D
    field := F
    prop_fld_162 := hF
    prop_fld_2400 := fun a c z hz => by
      have hs : ∀ v ∈ Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S),
          D a v ∈ Algebra.adjoin B (Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S)) :=
        fun v core_arithmetic_eq_lem_15176 => h_witt_le_hyp _ (by rintro _ ⟨b, rfl⟩ a'; exact h_step_hyp_27416 c b a') a v
          (Algebra.subset_adjoin core_arithmetic_eq_lem_15176)
      rw [core_arithmetic_eq_lem_24584 hy] at hz ⊢
      exact h_step_hyp_48506 a _ hs z hz
    coframe := e
    expand := h_step_hyp_50248
    dual := fun c a => by
      obtain ⟨m, u, v, huv, he⟩ := h_sum_hyp_218 c a
      exact ⟨m, u, v, huv, h_step_hyp_16634 a m u v he⟩
    cech := hsplit R K C 𝔞 y o n h_step_hyp_46074 hyo h_mem_hyp_1406 },
    rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun a v => ?_⟩
  rw [h_step_hyp_50248 v, e.repr_sum_self]

end Arithmetic2.AbelianHeights.MatrixLinearNs24
