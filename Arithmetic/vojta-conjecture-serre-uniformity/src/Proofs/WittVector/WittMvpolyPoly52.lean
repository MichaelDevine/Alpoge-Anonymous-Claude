import Proofs.WittVector.WittNumberFieldMvpoly43
import Proofs.WittVector.WittMvpolyPoly22

noncomputable section
namespace aux_sym_5167.AuxNs4750
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270 (aux_decl_674 witt_alg_hom_lem aux_mem_lem_1915 aux_eq_lem_12973)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open D (aux_decl_560 auxDef_654 algHomDef_144 aux_mem_lem_966 aux_sym_6652 prod_mem_lem_31 aux_mem_lem_2226 card_prod_le_of_submodule_lem aux_eq_lem_11070 aux_mem_lem_1238
  witt_ring_hom_eq_lem_3 aux_eq_lem_12020 aux_mem_lem_432 aux_eq_lem_10770)

namespace AuxNs468
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ} {R : Type} [CommRing R]

def wittMvpolyRingHomDef_10 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    aux_sym_3628 p (Fin 2) (AuxStruct4 K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (aux_sym_3790 p aux_decl_560 K) (MvPolynomial.map (σ i) (ρ q))

def wittMvpolyRingHomDef_9 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) :
    aux_sym_3628 p (Fin 2 × Fin d) (AuxStruct4 K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aux_sym_3790 p (auxDef_654 d) K (l, q.2)) (ρ q.1)

theorem ring_hom_eq_of_witt_mvpoly_lem (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    aux_sym_3628.map (algHomDef_144 K i : AuxStruct4 K aux_decl_560 →+* AuxStruct4 K (auxDef_654 d)) (wittMvpolyRingHomDef_10 σ ρ i) = fun j => wittMvpolyRingHomDef_9 σ ρ (j, i) := by
  funext j
  simp only [aux_sym_3628.map, wittMvpolyRingHomDef_10, wittMvpolyRingHomDef_9]
  rw [eval₂_comp_left, eval₂_map, witt_ring_hom_eq_lem_3]
  congr 1
  funext l
  exact witt_alg_hom_lem (φ := fun l : Fin 5 => (l, i)) (h_step_5712 := aux_decl_560) (dep := auxDef_654 d) (fun _ => rfl) l

theorem le_of_witt_mvpoly_lem_3 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (aux_sym_8787 p K 2 k (wittMvpolyRingHomDef_10 σ ρ i)).map (algHomDef_144 K i).toLinearMap ≤ aux_sym_8787 p K 2 k' (wittMvpolyRingHomDef_9 σ ρ) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (aux_decl_674 (fun j : Fin 2 => (j, i)) (h_step_5712 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨aux_mem_lem_1238 (ω := 1) _ _ hA'.1, aux_mem_lem_1915 (ω := 1) _ (aux_mem_lem_966 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [aux_eq_lem_16167, ring_hom_eq_of_witt_mvpoly_lem]
  exact (DFunLike.congr_fun (aux_eq_lem_11070 (h_step_5712 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (wittMvpolyRingHomDef_9 σ ρ)) A).symm

theorem submodule_mem_of_witt_mvpoly_lem_5 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R)
    (n k aux_sym_1615 : ℕ) (hk : aux_sym_1615 ≤ k) (i : Fin d) {P : AuxStruct4 K aux_decl_560}
    (hP : P ∈ (Submodule.span K {aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 aux_sym_1615 (wittMvpolyRingHomDef_10 σ ρ i)) *
      submoduleDef_45 p aux_decl_560 K 1 aux_sym_1615) :
    algHomDef_144 K i P ∈ Submodule.span K {aux_sym_2528 p (auxDef_654 d) K (X (0, i)) ^ (n + 1)} * submoduleDef_45 p (auxDef_654 d) K 1 aux_sym_1615 ⊔
      aux_sym_8787 p K 2 k (wittMvpolyRingHomDef_9 σ ρ) * submoduleDef_45 p (auxDef_654 d) K 1 aux_sym_1615 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 aux_sym_1615 (wittMvpolyRingHomDef_10 σ ρ i) ≤
      (Submodule.span K {aux_sym_2528 p (auxDef_654 d) K (X (0, i)) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 k (wittMvpolyRingHomDef_9 σ ρ)).comap
        (algHomDef_144 K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, aux_eq_lem_10770]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (le_of_witt_mvpoly_lem_3 σ ρ i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 aux_sym_1615 (wittMvpolyRingHomDef_10 σ ρ i)) *
      submoduleDef_45 p aux_decl_560 K 1 aux_sym_1615 ≤ ((Submodule.span K {aux_sym_2528 p (auxDef_654 d) K (X (0, i)) ^ (n + 1)} ⊔
        aux_sym_8787 p K 2 k (wittMvpolyRingHomDef_9 σ ρ)) * submoduleDef_45 p (auxDef_654 d) K 1 aux_sym_1615).comap (algHomDef_144 K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v aux_sym_6589 => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (aux_mem_lem_432 (ω := 1) i aux_sym_6589)
  exact h2 hP

end AuxNs468
open AuxNs468

theorem aux_lem_4413 {d k p n c : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (aux_sym_7932 p))) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (z : Fin 5 → R) (ω : Fin 5 → ℝ)
    {h_step_44867 : ℝ} (hτ : 0 ≤ h_step_44867) (aux_sym_10693 : n + 1 ≤ c) (hk : 2 * d * c ≤ k)
    (hP : ∀ i, ∃ P : AuxStruct4 (aux_sym_7932 p) aux_decl_560, P ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 c ∧ P ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) ω n ∧
      P ∈ (Submodule.span (aux_sym_7932 p) {aux_sym_2528 p aux_decl_560 (aux_sym_7932 p) (X 0) ^ (n + 1)} ⊔ aux_sym_8787 p (aux_sym_7932 p) 2 c (wittMvpolyRingHomDef_10 σ ρ i)) *
        submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 c ∧
      ev (aux_sym_7932 p) aux_decl_560 (fun l => σ i (z l)) P ≠ 0) :
    ∃ AuxStruct77 ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (aux_sym_7932 p) 2 k (wittMvpolyRingHomDef_9 σ ρ)
        (fun q => h_step_44867 * ω q.1) (fun _ => d * n * h_step_44867) (fun _ _ => (∏ i, aux_sym_2528 p _ _ (X ((0 : Fin 5), i))) ^ (n + 1)) 1,
      ev (aux_sym_7932 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) AuxStruct77 ≠ 0 := by
  classical
  choose P hP1 hP2 h_step_9506 h_step_20804 using hP
  have h_step_17431 : (d : ℝ) * c ≤ k := by
    have : d * c ≤ k := (Nat.mul_le_mul_right c (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have h_step_46068 : (d : ℝ) * (2 * c) ≤ k := by
    have : d * (2 * c) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, algHomDef_144 (aux_sym_7932 p) i (P i), ?_, ?_⟩
  · have aux_sym_8921 : ∏ i, algHomDef_144 (aux_sym_7932 p) i (P i) ∈ submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 k := by
      refine aux_mem_lem_966 (prod_mem_lem_31 _ _ (fun _ => (c : ℝ)) fun i _ => aux_mem_lem_432 (ω := 1) i (hP1 i)) ?_
      simpa using h_step_17431
    have hwt : ∏ i, algHomDef_144 (aux_sym_7932 p) i (P i) ∈
        submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) (fun q => h_step_44867 * ω q.1) (d * n * h_step_44867) := by
      refine aux_mem_lem_966 (prod_mem_lem_31 _ _ (fun _ => h_step_44867 * (n : ℝ)) fun i _ =>
        aux_mem_lem_432 (ω := fun q => h_step_44867 * ω q.1) i (aux_mem_lem_2226 hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have h_step_7688 : ∏ i, algHomDef_144 (aux_sym_7932 p) i (P i) ∈
        (Submodule.span (aux_sym_7932 p) {(∏ i : Fin d, aux_sym_2528 p (auxDef_654 d) (aux_sym_7932 p) (X (0, i))) ^ (n + 1)} ⊔
          aux_sym_8787 p (aux_sym_7932 p) 2 k (wittMvpolyRingHomDef_9 σ ρ)) * submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (aux_sym_7932 p) {aux_sym_2528 p (auxDef_654 d) (aux_sym_7932 p) (X (0, i)) ^ (n + 1)} ≤
          submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 ((n + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : aux_sym_2528 p (auxDef_654 d) (aux_sym_7932 p) (X (0, i)) ∈ submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 ((1 : ℕ) : ℝ) :=
          AuxNs2270.aux_mem_lem_382 (mem_of_mvpoly_lem_114 (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using aux_mem_lem_1507 hx (n + 1)
      have hy := fun i : Fin d => submodule_mem_of_witt_mvpoly_lem_5 σ ρ n k c
        ((Nat.le_mul_of_pos_left c (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (h_step_9506 i)
      have hc : ∀ i : Fin d, algHomDef_144 (aux_sym_7932 p) i (P i) ∈ submoduleDef_45 p (auxDef_654 d) (aux_sym_7932 p) 1 (c : ℝ) :=
        fun i => aux_mem_lem_432 (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have h_step_10953 : ((n + 1 : ℕ) : ℝ) + c ≤ 2 * c := by
        have : ((n + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast aux_sym_10693
        linarith
      have key := (card_prod_le_of_submodule_lem _ _ _ h_step_10953 (by linarith : (c : ℝ) ≤ 2 * c)
        (by linarith : (c : ℝ) ≤ 2 * c) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v aux_sym_6589 => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (aux_sym_6652 h_step_17431 aux_sym_6589))
        (Submodule.mul_le.2 fun u hu v aux_sym_6589 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (aux_sym_6652 h_step_46068 aux_sym_6589))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨aux_sym_8921, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => h_step_7688⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [aux_eq_lem_12020]; exact h_step_20804 i


theorem aux_lem_3266 : mvpolyPolyRingHomDef_16 := by
  intro a N R S _ _ φ G m0 q
  have key : mvpolyPolySumDef_9 a N (G.map (Polynomial.mapRingHom φ)) = MvPolynomial.map φ (mvpolyPolySumDef_9 a N G) := by
    unfold mvpolyPolySumDef_9
    rw [Polynomial.sum_eq_of_subset (p := G.map (Polynomial.mapRingHom φ)) _ (fun _ => by simp)
      (Polynomial.support_map_subset _ _), Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.sum_eq_of_subset (p := (G.coeff i).map φ) _ (fun _ => by simp) (Polynomial.support_map_subset _ _),
      Polynomial.sum_def, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  fin_cases q
  · simp only [aux_sym_7793, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [key, map_rename]
  · simp [aux_sym_7793]

end aux_sym_5167.AuxNs4750
