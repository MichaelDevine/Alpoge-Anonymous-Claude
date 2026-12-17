module
public import Proofs.MvPolynomial.MvpolySubmoduleLinIndepLe
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly8

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs523

attribute [local instance] AuxNs400.mvpolyAevalDef_96 AuxNs400.mvpolyLocalizationDef_7

theorem aux_sym_1835 : auxDef_6484 := by
  intro h_step_11737 hCS G G' aux_sym_5952 hS h_step_33883 h_step_30401 E g ι _ w hw
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hA : AuxNs32.AuxNs2804 G := hS.1.1
  have hR : AuxNs32.aux_sym_309 G := hS.1.2.1
  have hQ : AuxNs32.Quot G := hS.1.2.2.2.2.1
  obtain ⟨M⟩ := h_step_33883 E g ι w hw
  have h1 : G g ≤ G^[1] g := le_rfl
  have h_step_47979 : 1000 ≤ G^[2] g := hG.aux_le_lem_4309 g
  have h2 : 2 * G g + 1 ≤ G^[3] g := by
    have := hG.aux_sym_266 (hG.aux_sym_266 h1 h1) (le_trans (by norm_num) h_step_47979 : 1 ≤ G^[2] g)
    rw [two_mul]; exact this
  have h_step_21241 : 8 * G g ^ 2 ≤ G^[3] g := by
    have hsq : G g ^ 2 ≤ G^[2] g := by rw [sq]; exact hG.aux_sym_351 h1 h1
    exact hG.aux_sym_351 (le_trans (by norm_num) h_step_47979 : 8 ≤ G^[2] g) hsq
  have hdim : M.dim ≤ G^[6] g := M.size.1.trans (hG.up h1 (by norm_num))
  have aux_sym_8921 : M.minimal.natDegree ≤ G^[6] g := M.size.2.2.2.2.2.1.1.trans (hG.up h1 (by norm_num))
  have hsize : G (2 * G g + 1) ≤ G^[6] g := hG.up (hG.aux_le_lem_6 h2) (by norm_num)
  have hdisc : ∀ k, aux_sym_388 (G^[k] (G^[6] g)) M.aux_sym_8326 := fun k =>
    aux_lem_27466 ((hG.up h_step_21241 (by norm_num)).trans (hG.aux_sym_582 k _)) M.aux_lem_8658
  have h_step_12366 : map (algebraMap ℤ ℚ) M.aux_sym_8326 ≠ 0 := fun h =>
    M.aux_ne_zero_lem_217 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have aux_sym_5024 : ∀ k (O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.mvpolySubmoduleSubalgebraDef (G^[k] (G^[6] g)) O →
      M.order ≤ O → (O' : Set (gen w)) = aux_decl_480 (mvpolySubalgebraDef O (map (algebraMap ℤ ℚ) M.aux_sym_8326)) →
      M.mvpolySubmoduleSubalgebraDef (G^[k + 1] (G^[6] g)) O' := fun k O O' hP h_step_26703 h_step_27837 => by
    rw [Function.iterate_succ_apply']; exact M.of_mvpoly_alg_hom_lem_8 G h_step_30401 (hdisc k) hP h_step_26703 h_step_27837
  have hchain : ∃ j ≤ M.mvpolyLocalizationDef.dim * (map (algebraMap ℤ ℚ) M.aux_sym_8326).totalDegree,
      ∃ O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w), M.mvpolySubmoduleSubalgebraDef (G^[j] (G^[6] g)) O ∧ M.order ≤ O ∧
        (Subalgebra.toSubmodule O).FG ∧ ∀ x : gen w, IsIntegral (MvPolynomial (Fin M.dim) ℚ) x → x ∈ O :=
    mvpoly_subalgebra_le_of_submodule_lem h_step_11737 hCS G M.mvpolySubmoduleSubalgebraDef (G^[6] g) M.mvpolyLocalizationDef.dim M.mvpolyLocalizationDef.basis
      (map (algebraMap ℤ ℚ) M.aux_sym_8326) M.order M.alg_hom_injective_lem M.lin_indep_lem_74 M.mvpoly_submodule_lem_2 h_step_12366
      (fun _ hx => M.alg_hom_mem_of_mvpoly_lem_2 hx) M.subalgebra_lem_3 (M.of_poly_lem_88 G hR hdim aux_sym_8921 hsize) aux_sym_5024
  obtain ⟨j, hj, O, ⟨z, hz, aux_sym_9871⟩, -, hfg, aux_sym_3246⟩ := hchain
  have h_step_3397 : j + 8 ≤ G^[99] g := by
    have h_step_39227 : (map (algebraMap ℤ ℚ) M.aux_sym_8326).totalDegree ≤ 8 * G g ^ 2 := M.mvpoly_alg_hom_le_lem
    have hpd : M.mvpolyLocalizationDef.dim ≤ G g := by rw [M.poly_eq_lem]; exact M.size.2.2.2.2.2.1.1
    have hj' : j ≤ G g * (8 * G g ^ 2) := hj.trans (Nat.mul_le_mul hpd h_step_39227)
    have aux_sym_8200 : G g * (8 * G g ^ 2) ≤ G^[4] g := hG.aux_sym_351 (hG.up h1 (by norm_num)) h_step_21241
    have h_step_46257 : 8 ≤ G^[4] g := hG.up (le_trans (by norm_num) h_step_47979 : 8 ≤ G^[2] g) (by norm_num)
    exact (hG.aux_sym_266 (hj'.trans aux_sym_8200) h_step_46257).trans (hG.aux_sym_3857 (by norm_num) le_rfl)
  have h_step_26588 : G^[j + 8] g ≤ G' g := by
    have := aux_sym_5952.2 g
    rw [Function.iterate_one] at this
    exact (hG.aux_sym_3857 h_step_3397 le_rfl).trans this
  have h_step_13601 : G^[j] (G^[6] g) = G^[j + 6] g := (Function.iterate_add_apply G j 6 g).symm
  have h_step_35702 : G (G (G^[j] (G^[6] g))) = G^[j + 8] g := by
    rw [h_step_13601, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
  have h_step_51129 : G^[j] (G^[6] g) ≤ G' g := by
    rw [h_step_13601]; exact (hG.aux_sym_3857 (by omega) le_rfl).trans h_step_26588
  have h_step_8699 : 0 < G^[j] (G^[6] g) :=
    lt_of_lt_of_le (Nat.zero_lt_of_lt (hG.aux_sym_117 g)) ((hG.up h1 (by norm_num)).trans (hG.aux_sym_582 j _))
  have h_step_2978 : g ≤ G^[j] (G^[6] g) := (hG.aux_sym_582 6 g).trans (hG.aux_sym_582 j _)
  let aux_sym_8275 : Fin (G' g) → E.K := fun i => (z ⟨i % G^[j] (G^[6] g), Nat.mod_lt _ h_step_8699⟩ : E.K)
  have hmem : ∀ k, z k ∈ O := fun k => by
    have : z k ∈ Subalgebra.toSubmodule O := hz ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  have aux_sym_2965 : ∀ k, aux_sym_9536 (G' g) E.y (z k : E.K) := fun k => by
    have h_step_9403 : M.auxDef_8051.AuxStruct302 (G^[j] (G^[6] g)) w := ⟨aux_sym_9871.1, hw.2.1.trans h_step_2978, fun l => aux_lem_3156
      ((hG.aux_le_lem_9759 3 h2).trans ((hG.up le_rfl (by norm_num)).trans (hG.aux_sym_582 j _)))
      (M.aux_lem_5830 G hA hG l)⟩
    have hq := hQ M.auxDef_8051 _ ι w (z k : E.K) h_step_9403 (aux_sym_9871.2.2 k) (z k).2
    have hr := (hR E (G (G^[j] (G^[6] g))) ι).1 w (z k : E.K)
      (fun l => aux_lem_3156 (h_step_2978.trans (hG.aux_sym_117 _).le) (hw.2.2 l)) hq
    rw [h_step_35702] at hr
    exact aux_lem_3156 h_step_26588 hr
  refine ⟨aux_sym_8275, ⟨hw.1.trans (h_step_2978.trans h_step_51129), (Fintype.card_fin _).le, fun i => aux_sym_2965 _⟩, fun i => ⟨(z _).2, ?_⟩, ?_⟩
  · exact M.aux_lem_22692 (M.of_mvpoly_lem_2 (IsIntegral.of_mem_of_fg O hfg _ (hmem _)))
  · intro x hxw hx
    let xl : gen w := ⟨x, hxw⟩
    have h_step_30374 : xl ∈ Subalgebra.toSubmodule O := aux_sym_3246 xl (M.mvpoly_lem_184 (M.aux_lem_9531 hx))
    rw [hz] at h_step_30374
    have h_step_44965 : x ∈ (Submodule.span (subalgebraDef_35 M.auxDef_4476) (Set.range fun k => (z k : E.K)) : Set E.K) := by
      rw [M.mvpoly_submodule_lem z]; exact ⟨xl, h_step_30374, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h_step_44965
    rw [← hc]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : (k : ℕ) < G' g := lt_of_lt_of_le k.2 h_step_51129
    have hzf : aux_sym_8275 ⟨k, hk⟩ = (z k : E.K) := by simp only [aux_sym_8275, Nat.mod_eq_of_lt k.2]
    have aux_sym_2955 : c k • (z k : E.K) = (Subalgebra.inclusion M.aux_le_lem_4920 (c k)) • aux_sym_8275 ⟨k, hk⟩ := by
      rw [hzf]; rfl
    rw [aux_sym_2955]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end aux_sym_5167.AuxNs2876
