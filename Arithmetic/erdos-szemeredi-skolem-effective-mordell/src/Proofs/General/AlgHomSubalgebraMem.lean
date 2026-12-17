module
public import Proofs.Derivation.DerivationKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

variable {B S R K C : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]

private theorem aux_mem_lem_2171 [Algebra R K] (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ subalgebraDef_21 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem alg_hom_eq_lem_355 [Algebra S K] {x : C → Sˣ} {y : C → Kˣ}
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (a c : C) :
    algebraMap S K ((x a * (x c)⁻¹ : Sˣ) : S) = ((y a * (y c)⁻¹ : Kˣ) : K) := by
  obtain rfl : y = fun a => Units.map (algebraMap S K : S →* K) (x a) :=
    funext fun a => Units.ext (hy a)
  rw [← map_inv, ← map_mul]
  rfl

private theorem alg_hom_lem_206 [Algebra R K] [Algebra S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) :
    subalgebraDef_21 R y c =
      Algebra.adjoin R (algebraMap S K '' Set.range fun a => ((x a * (x c)⁻¹ : Sˣ) : S)) := by
  rw [subalgebraDef_21, ← Set.range_comp]
  simp only [Function.comp_def, alg_hom_eq_lem_355 hy]

private theorem alg_hom_mem_lem_24 [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) {v : S}
    (aux_sym_6589 : v ∈ subalgebraDef_21 B x c) : algebraMap S K v ∈ subalgebraDef_21 R y c := by
  rw [alg_hom_lem_206 hy]
  unfold subalgebraDef_21 at aux_sym_6589
  induction aux_sym_6589 using Algebra.adjoin_induction with
  | mem v aux_sym_6589 => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ aux_sym_6589)
  | algebraMap b =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B R K]
    exact Subalgebra.algebraMap_mem _ _
  | add v w _ _ aux_sym_6589 hw => rw [map_add]; exact add_mem aux_sym_6589 hw
  | mul v w _ _ aux_sym_6589 hw => rw [map_mul]; exact mul_mem aux_sym_6589 hw

private theorem alg_hom_eq_lem_119 [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K]
    [Algebra.IsPushout B R S K] : Algebra.adjoin R (Set.range (algebraMap S K)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  refine (Algebra.IsPushout.out (R := B) (S := R) (R' := S) (S' := K)).inductionOn z
    (fun v => Algebra.subset_adjoin ⟨v, rfl⟩) (fun r _ hz => Subalgebra.smul_mem _ hz r)
    fun _ _ hz hw => add_mem hz hw

private theorem alg_hom_eq_lem_212 [Algebra B S] [Algebra R K] [Algebra S K]
    (h_step_28292 : auxDef_10320) {x : C → Sˣ} {y : C → Kˣ} {o : C} (hxo : x o = 1)
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c c' : C) (v : S)
    (aux_sym_6589 : v ∈ subalgebraDef_21 B x c) :
    ∃ τ ∈ subalgebraDef_21 B x c', τ * v ∈ subalgebraDef_21 B x c' ∧
      ∃ θ ∈ subalgebraDef_21 R y c ⊔ subalgebraDef_21 R y c', θ * algebraMap S K τ = 1 := by
  obtain ⟨N, hN⟩ := (h_step_28292 B S C x o hxo).2 c c' v aux_sym_6589
  refine ⟨_, pow_mem (aux_mem_lem_2171 x c c') N, hN, ((y c' * (y c)⁻¹ : Kˣ) : K) ^ N,
    Algebra.mem_sup_left (pow_mem (aux_mem_lem_2171 y c' c) N), ?_⟩
  rw [map_pow, alg_hom_eq_lem_355 hy, ← mul_pow, ← Units.val_mul,
    show y c' * (y c)⁻¹ * (y c * (y c')⁻¹) = 1 by group, Units.val_one, one_pow]

theorem aux_lem_2595 : auxDef_2273 := by
  intro hsplit h_step_28292 aux_sym_2511 hframe B S R K C _ _ _ _ _ _ _ _ _ _ _ _ _ _ g n n' 𝔞 x y o e hn hxo
    hy hadj hsmooth h_step_24246 h_step_35907 hinj h_step_40667 h_step_17180
  have hyo : y o = 1 := Units.ext (by rw [hy, hxo, Units.val_one, map_one, Units.val_one])
  obtain ⟨D, h_step_44473, h_step_14642, h_step_1592⟩ := hframe B S g e
  choose F hF h_step_42932 using fun a => aux_sym_2511 B S R K (D a)
  refine ⟨{
    base := algebraMap B R
    red := algebraMap S K
    aux_sym_6228 := fun b =>
      (IsScalarTower.algebraMap_apply B S K b).symm.trans (IsScalarTower.algebraMap_apply B R K b)
    injective := hinj
    fld_630 := alg_hom_eq_lem_119 (B := B)
    lt := hn
    aux_sym_4269 := subalgebraDef_21 B x
    aux_sym_7565 := subalgebraDef_21 R y
    overlap := fun c c' => subalgebraDef_21 R y c ⊔ subalgebraDef_21 R y c'
    pole := fun c => ((y c)⁻¹ : Kˣ)
    origin := o
    aux_sym_622 := fun c => by
      simpa [hyo] using aux_mem_lem_2171 (R := R) y o c
    fld_2150 := by simp [hyo]
    aux_sym_9511 := fun c _ aux_sym_6589 => alg_hom_mem_lem_24 hy c aux_sym_6589
    fld_421 := fun _ _ => le_sup_left
    fld_2070 := fun _ _ => le_sup_right
    exists_unit := (h_step_28292 B S C x o hxo).1 hadj
    fld_2215 := alg_hom_eq_lem_212 h_step_28292 hxo hy
    smooth := hsmooth
    derivation_fld := D
    field := F
    fld_181 := hF
    fld_2992 := fun a c z hz => by
      have hs : ∀ v ∈ Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S),
          D a v ∈ Algebra.adjoin B (Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S)) :=
        fun v aux_sym_6589 => h_step_1592 _ (by rintro _ ⟨b, rfl⟩ a'; exact h_step_24246 c b a') a v
          (Algebra.subset_adjoin aux_sym_6589)
      rw [alg_hom_lem_206 hy] at hz ⊢
      exact h_step_42932 a _ hs z hz
    coframe := e
    expand := h_step_44473
    dual := fun c a => by
      obtain ⟨m, u, v, huv, he⟩ := h_step_35907 c a
      exact ⟨m, u, v, huv, h_step_14642 a m u v he⟩
    cech := hsplit R K C 𝔞 y o n h_step_40667 hyo h_step_17180 },
    rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun a v => ?_⟩
  rw [h_step_44473 v, e.repr_sum_self]

end aux_sym_5167.aux_sym_6953.AuxNs60
