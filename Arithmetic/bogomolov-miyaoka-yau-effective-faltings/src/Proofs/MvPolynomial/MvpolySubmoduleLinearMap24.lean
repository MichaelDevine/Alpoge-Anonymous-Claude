import Proofs.MvPolynomial.MvpolyPolyAlgHom24
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486

open aux_sym_5167.AuxNs6291

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem aux_lem_15659 [AuxNs699 k F] (hL : AuxNs2638) {P : aux_sym_9762 k F} {E : AuxNs84 k F}
    (hE : ∀ Q, Q ≠ P → E Q = 0) {h : F} (hh : h ∈ aux_sym_2217 k E) {Q : aux_sym_9762 k F} (hQ : Q ≠ P) :
    Q.aux_decl_218 0 h := by
  have := (hL.aux_sym_3971 k F E h).mp hh Q
  rwa [hE Q hQ, neg_zero] at this

theorem aux_lem_580 [AuxNs699 k F] (hL : AuxNs2638) (Q : aux_sym_9762 k F) {h : F} (hh : Q.aux_decl_218 1 h) :
    Q.val h = 0 :=
  Q.aux_lem_611 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (by simpa using hh)

theorem of_alg_hom_lem_109 [AuxNs699 k F] (hL : AuxNs2638) (Q : aux_sym_9762 k F) {h : F} {c : k} {m : ℤ}
    (hm : 0 ≤ m) (hh : Q.aux_decl_218 m (h - algebraMap k F c)) : Q.aux_decl_218 0 h := by
  have e : h = (h - algebraMap k F c) + algebraMap k F c := by ring
  rw [e]
  exact hL.aux_sym_3120 k F Q 0 _ _ (Q.aux_lem_27824 hm hh) (Q.aux_sym_1816 hL.fld_124 c)

theorem aux_lem_18349 [AuxNs699 k F] (hL : AuxNs2638) (Q : aux_sym_9762 k F) {z h : F} (hz : Q.aux_sym_61 z = 1) {m : ℤ}
    (hh : Q.aux_decl_218 (m + 1) h) : Q.aux_decl_218 m (h / z) := by
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    rw [Q.aux_sym_210] at hz
    exact absurd hz (by norm_num)
  have hi : Q.aux_decl_218 (-1) z⁻¹ := Or.inr (by rw [Q.aux_eq_lem_15486 hL.aux_sym_7194 h_step_18726, hz])
  have := Q.aux_sym_1014 hL.aux_sym_7194 hh hi
  rw [div_eq_mul_inv]
  simpa using this

theorem mvpoly_linear_map_eq_zero_lem [AuxNs699 k F] (hL : AuxNs2638) (P : aux_sym_9762 k F) (v : Fin 2 → F) (p : Fin 2 → k)
    (h_step_42453 : (∃ Q : aux_sym_9762 k F, ∀ i, Q.aux_decl_218 1 (v i - algebraMap k F (p i))) ∧
      ∀ Q : aux_sym_9762 k F, (∀ i, Q.aux_decl_218 1 (v i - algebraMap k F (p i))) →
        (∀ Q' : aux_sym_9762 k F, (∀ i, Q'.aux_decl_218 1 (v i - algebraMap k F (p i))) → Q' = Q) →
        ∀ i, Q.aux_decl_218 2 (v i - algebraMap k F (p i)))
    (hP : ∀ Q : aux_sym_9762 k F, (∀ i, Q.aux_decl_218 1 (v i - algebraMap k F (p i))) → Q ≠ P) :
    ∃ (S : Finset (aux_sym_9762 k F)) (τ : aux_sym_9762 k F → F),
      (∀ Q ∈ S, ∀ i, Q.aux_decl_218 1 (v i - algebraMap k F (p i))) ∧ (∀ Q ∈ S, Q.aux_decl_218 0 (τ Q)) ∧
      ∀ E : AuxNs84 k F, (∀ Q, Q ≠ P → E Q = 0) → ∃ lam : aux_sym_2217 k E →ₗ[k] k,
        (∀ h : aux_sym_2217 k E, (∃ g : MvPolynomial (Fin 2) k, (h : F) = MvPolynomial.aeval v g) →
          lam h = 0) ∧
        (∀ h : aux_sym_2217 k E, (∀ Q ∈ S, Q.aux_decl_218 2 (h : F)) → lam h = 0) ∧
        (∀ h : aux_sym_2217 k E, (∀ Q ∈ S, Q.aux_decl_218 2 ((h : F) - τ Q)) → lam h = 1) := by
  classical
  obtain ⟨⟨Q, hQ⟩, huniq⟩ := h_step_42453
  have hM := hL.aux_sym_7194
  have hA := hL.aux_sym_3120
  have hC := hL.fld_124
  have hV := hL.aux_sym_7926
  have aux_sym_8159 : ∀ R : aux_sym_9762 k F, (∀ i, R.aux_decl_218 1 (v i - algebraMap k F (p i))) →
      ∀ g : MvPolynomial (Fin 2) k, R.val (MvPolynomial.aeval v g) = MvPolynomial.eval p g :=
    fun R hR g => R.aux_lem_611 hM hA hC hV
      (alg_hom_aeval_lem_6 hL R v p (fun i => of_alg_hom_lem_109 hL R zero_le_one (hR i)) hR g)
  by_cases h2 : ∃ Q' : aux_sym_9762 k F, (∀ i, Q'.aux_decl_218 1 (v i - algebraMap k F (p i))) ∧ Q' ≠ Q
  · obtain ⟨Q', hQ', aux_sym_8036⟩ := h2
    refine ⟨{Q, Q'}, fun R => if R = Q then 1 else 0, ?_, ?_, ?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact hQ
      · rw [Finset.mem_singleton.mp hR]; exact hQ'
    · intro R _
      show R.aux_decl_218 0 (if R = Q then (1 : F) else 0)
      split_ifs
      · simpa using R.aux_sym_1816 hC 1
      · exact Or.inl rfl
    intro E hE
    have hreg : ∀ R : aux_sym_9762 k F, (∀ i, R.aux_decl_218 1 (v i - algebraMap k F (p i))) →
        ∀ h : aux_sym_2217 k E, R.aux_decl_218 0 (h : F) := fun R hR h => aux_lem_15659 hL hE h.2 (hP R hR)
    refine ⟨{ toFun := fun h => Q.val (h : F) - Q'.val (h : F), map_add' := ?_, map_smul' := ?_ },
      ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add]
      rw [Q.aux_lem_530 hM hA hC hV (hreg Q hQ h) (hreg Q hQ h'),
        Q'.aux_lem_530 hM hA hC hV (hreg Q' hQ' h) (hreg Q' hQ' h')]
      ring
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply]
      rw [Q.aux_lem_585 hM hA hC hV (Q.aux_sym_1816 hC c) (hreg Q hQ h),
        Q'.aux_lem_585 hM hA hC hV (Q'.aux_sym_1816 hC c) (hreg Q' hQ' h),
        Q.alg_hom_eq_lem_71 hM hA hC hV, Q'.alg_hom_eq_lem_71 hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hg, aux_sym_8159 Q hQ g, aux_sym_8159 Q' hQ' g, sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [aux_lem_580 hL Q (Q.aux_lem_27824 (by norm_num) (hh Q (by simp))),
        aux_lem_580 hL Q' (Q'.aux_lem_27824 (by norm_num) (hh Q' (by simp))), sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := hh Q (by simp)
      have h0 := hh Q' (by simp)
      simp only [ite_true] at h1
      simp only [aux_sym_8036, ite_false, sub_zero] at h0
      rw [Q.aux_lem_611 hM hA hC hV (c := 1) (by simpa using Q.aux_lem_27824 (by norm_num) h1),
        aux_lem_580 hL Q' (Q'.aux_lem_27824 (by norm_num) h0), sub_zero]
  · push Not at h2
    have h_step_21208 := huniq Q hQ h2
    have hz := Q.aux_eq_lem_12895 hL.fld_1474
    have h_step_18726 := Q.aux_ne_zero_lem_266 hL.fld_1474
    refine ⟨{Q}, fun _ => Q.aux_sym_350, ?_, ?_, ?_⟩
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      exact hQ
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      show Q.aux_decl_218 0 Q.aux_sym_350
      exact Or.inr (by rw [hz]; norm_num)
    intro E hE
    have hreg : ∀ h : aux_sym_2217 k E, Q.aux_decl_218 0 (h : F) := fun h => aux_lem_15659 hL hE h.2 (hP Q hQ)
    have hq : ∀ h : F, Q.aux_decl_218 0 h → Q.aux_decl_218 0 ((h - algebraMap k F (Q.val h)) / Q.aux_sym_350) :=
      fun h hh => aux_lem_18349 hL Q hz (by simpa using Q.aux_sym_1310 hV hh)
    let aux_sym_2133 : F → k := fun h => Q.val ((h - algebraMap k F (Q.val h)) / Q.aux_sym_350)
    refine ⟨{ toFun := fun h => aux_sym_2133 h, map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add, aux_sym_2133]
      have e : ((h : F) + h' - algebraMap k F (Q.val ((h : F) + h'))) / Q.aux_sym_350 =
          ((h : F) - algebraMap k F (Q.val h)) / Q.aux_sym_350 +
            ((h' : F) - algebraMap k F (Q.val h')) / Q.aux_sym_350 := by
        rw [Q.aux_lem_530 hM hA hC hV (hreg h) (hreg h'), map_add]
        ring
      rw [e, Q.aux_lem_530 hM hA hC hV (hq _ (hreg h)) (hq _ (hreg h'))]
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply, aux_sym_2133]
      have e : (algebraMap k F c * h - algebraMap k F (Q.val (algebraMap k F c * h))) / Q.aux_sym_350 =
          algebraMap k F c * (((h : F) - algebraMap k F (Q.val h)) / Q.aux_sym_350) := by
        rw [Q.aux_lem_585 hM hA hC hV (Q.aux_sym_1816 hC c) (hreg h), Q.alg_hom_eq_lem_71 hM hA hC hV, map_mul]
        ring
      rw [e, Q.aux_lem_585 hM hA hC hV (Q.aux_sym_1816 hC c) (hq _ (hreg h)), Q.alg_hom_eq_lem_71 hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, aux_sym_2133]
      rw [hg, aux_sym_8159 Q hQ g]
      refine aux_lem_580 hL Q (aux_lem_18349 hL Q hz ?_)
      simpa using alg_hom_aeval_lem_6 hL Q v p (fun i => of_alg_hom_lem_109 hL Q zero_le_one (hQ i)) h_step_21208 g
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, aux_sym_2133]
      have h2' := hh Q (by simp)
      rw [aux_lem_580 hL Q (Q.aux_lem_27824 (by norm_num) h2'), map_zero, sub_zero]
      exact aux_lem_580 hL Q (aux_lem_18349 hL Q hz (by simpa using h2'))
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, aux_sym_2133]
      have h2' := hh Q (by simp)
      have aux_sym_10234 : Q.aux_decl_218 1 Q.aux_sym_350 := Or.inr (by rw [hz])
      have h1 : Q.aux_decl_218 1 (h : F) := by
        have e : (h : F) = ((h : F) - Q.aux_sym_350) + Q.aux_sym_350 := by ring
        rw [e]
        exact hA k F Q 1 _ _ (Q.aux_lem_27824 (by norm_num) h2') aux_sym_10234
      rw [aux_lem_580 hL Q h1, map_zero, sub_zero]
      apply Q.aux_lem_611 hM hA hC hV
      have e : (h : F) / Q.aux_sym_350 - algebraMap k F 1 = ((h : F) - Q.aux_sym_350) / Q.aux_sym_350 := by
        rw [map_one, sub_div, div_self h_step_18726]
      rw [e]
      exact aux_lem_18349 hL Q hz (by simpa using h2')

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486
