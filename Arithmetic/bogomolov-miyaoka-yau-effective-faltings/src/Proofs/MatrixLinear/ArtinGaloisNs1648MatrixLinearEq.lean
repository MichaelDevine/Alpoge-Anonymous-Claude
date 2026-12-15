import Proofs.ArtinGalois.ArtinGaloisNs1648CombinatoricsGraphNs172

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
open ArtinGaloisNs1868.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem matrix_linear_eq_of_coeff_lem_6 {W : ValuationSubring K} {q : K[X]} (hq : ∀ n, q.coeff n ∈ W) :
    ∃ P : W[X], P.map (algebraMap W K) = q :=
  (mem_lifts q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hq n⟩, rfl⟩)

theorem matrix_linear_prop_lem_984 (f : L) {x y : L} {p q : K[X]} (hp : IsMatrixLinearEqPred782 f x p) (hq : IsMatrixLinearEqPred782 f y q) :
    IsMatrixLinearEqPred782 f (x - y) (p - q) := by
  rw [IsMatrixLinearEqPred782, map_sub, AddSubgroupClass.coe_sub, hp, hq, map_sub]

def matrixLinearDef_944 (W : ValuationSubring K) (f : L) : L →ₗ[W] L where
  toFun x := f * x
  map_add' := mul_add f
  map_smul' c x := by change f * ((c : K) • x) = (c : K) • (f * x); rw [mul_smul_comm]

theorem matrix_linear_mem_lem_352 (W : ValuationSubring K) (f x : L) : matrixLinearDef_944 W f x = f * x := rfl

theorem matrix_linear_eq_lem_13642 {W : ValuationSubring K} {a : K} (ha : a ∈ W) (x : L) : (⟨a, ha⟩ : W) • x = a • x := rfl

theorem submodule_iff_lem_164 (W : ValuationSubring K) {r : ℕ} (e : Fin r → L) (j : Fin r) : ArtinGaloisNs544 W.toSubring e (e j) := by
  classical
  exact ⟨Pi.single j 1, fun i => by by_cases hij : i = j <;> simp [hij], by simp [Pi.single_apply]⟩

theorem matrix_linear_prop_of_submodule_lem_84 {W : ValuationSubring K} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, ArtinGaloisNs544 W.toSubring e x ↔ x ∈ S) : S.FG := by
  have h_mem_hyp_2074 : S = Submodule.span W (Set.range e) := by
    refine le_antisymm (fun x hx => ?_)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (he _).1 (submodule_iff_lem_164 W e j)))
    obtain ⟨a, ha, hx⟩ := (he x).2 hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← matrix_linear_eq_lem_13642 (W := W) (ha j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [h_mem_hyp_2074]
  exact Submodule.fg_span (Set.finite_range e)

theorem ideal_mem_of_lin_indep_submodule_lem {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, ArtinGaloisNs544 W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : tot_deg_sum_prod_exists_lem W f) => V.1.zmodZmodDef (e i)))
    {w : L} (hw : w ∈ S) (h0 : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.zmodZmodDef w = 0) : w ∈ maximalIdeal W • S := by
  have artin_galois_eq_lem_10008 : ∀ j, e j ∈ S := fun j => (he _).1 (submodule_iff_lem_164 W e j)
  obtain ⟨a, ha, hwa⟩ := (he w).2 hw
  have ha' : ∀ j, a j ∈ W := ha
  have ha0 : ∀ j, residue W ⟨a j, ha' j⟩ = 0 := by
    refine Fintype.linearIndependent_iff.1 hli (fun j => residue W ⟨a j, ha' j⟩) ?_
    funext V
    rw [Finset.sum_apply, Pi.zero_apply, ← h0 V.1 V.2, hwa]
    have hmem : ∀ j ∈ Finset.univ, a j • e j ∈ V.1.V := fun j _ => by
      rw [Algebra.smul_def]; exact mul_mem ((V.1.above (a j)).2 (ha' j)) (hS _ (artin_galois_eq_lem_10008 j) V.1 V.2)
    rw [(sum_eq_lem_1344 V.1 _ _ hmem).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_step_hyp_62094 := hS _ (artin_galois_eq_lem_10008 j) V.1 V.2
    rw [Pi.smul_apply, Algebra.smul_def (a j), V.1.zmod_le_lem_74 ((V.1.above (a j)).2 (ha' j)) h_step_hyp_62094]
    rw [show algebraMap K L (a j) = algebraMap K L ((⟨a j, ha' j⟩ : W) : K) from rfl, V.1.val_iff_lem_208,
      ← Algebra.smul_def]
  rw [hwa]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← matrix_linear_eq_lem_13642 (W := W) (ha' j)]
  exact Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (ha0 j)) (artin_galois_eq_lem_10008 j)

theorem matrix_linear_le_of_lin_indep_submodule_lem_4 {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S N : Submodule W L}
    (he : ∀ x, ArtinGaloisNs544 W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : tot_deg_sum_prod_exists_lem W f) => V.1.zmodZmodDef (e i)))
    (hN : ∀ x ∈ S, ∃ y ∈ N, x - y ∈ S ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.zmodZmodDef (x - y) = 0) : S ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal W) (matrix_linear_prop_of_submodule_lem_84 he)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun x hx => ?_
  obtain ⟨y, hy, h1, h2⟩ := hN x hx
  have ex : x = y + (x - y) := by ring
  rw [ex]
  exact Submodule.add_mem_sup hy (ideal_mem_of_lin_indep_submodule_lem he hS hli h1 h2)

theorem matrix_linear_prop_lem_1828 {W : ValuationSubring K} {f : L} {d : ℕ} (β : Fin d → L) {x y z : L} {P ArtinGaloisNs1868 PolynomialRingsNs1260 : Fin d → W[X]}
    (hP : ∀ a, IsMatrixLinearEqPred782 f (x * β a) ((P a).map (algebraMap W K)))
    (hPa : ∀ a, IsMatrixLinearEqPred782 f (y * β a) ((ArtinGaloisNs1868 a).map (algebraMap W K)))
    (hPb : ∀ a, IsMatrixLinearEqPred782 f (z * β a) ((PolynomialRingsNs1260 a).map (algebraMap W K)))
    (h_exists_hyp_268 : ∀ a, (P a).map (residue W) = (ArtinGaloisNs1868 a).map (residue W) + X * (PolynomialRingsNs1260 a).map (residue W)) :
    ∃ q : Fin d → W[X], (∀ a, IsMatrixLinearEqPred782 f ((x - (y + f * z)) * β a) ((q a).map (algebraMap W K))) ∧
      ∀ a, (q a).map (residue W) = 0 := by
  refine ⟨fun a => P a - (ArtinGaloisNs1868 a + X * PolynomialRingsNs1260 a), fun a => ?_, fun a => ?_⟩
  · have e : (x - (y + f * z)) * β a = x * β a - (y * β a + f * (z * β a)) := by ring
    rw [e]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    exact matrix_linear_prop_lem_984 f (hP a) (artin_galois_eq_lem_6724 f (hPa a) (artin_galois_eq_lem_6308 f (hPb a)))
  · simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    rw [h_exists_hyp_268 a, sub_self]

theorem coeff_iff_lem_50 {W : ValuationSubring K} {f : L} {d : ℕ} {β : Basis (Fin d) K⟮f⟯ L} {n : ℕ} {v} :
    v ∈ T W f β n ↔ ∃ x ∈ CombinatoricsGraphNs172 W f n, ∃ P : Fin d → W[X],
      (∀ a, IsMatrixLinearEqPred782 f (x * β a) ((P a).map (algebraMap W K))) ∧ v = fun a => (P a).map (residue W) := Iff.rfl

theorem approx [IsAlgClosed K] [CoreArithmeticNs2252 K L] {W : ValuationSubring K} {f : L} {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)
    (linear_recurrence_eq_lem_96 : f ≠ 0) (hfc : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, f ∈ V.V) {n : ℕ}
    (hz : ∀ w, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, w ∈ V.V) → ∀ q : Fin d → W[X],
      (∀ a, IsMatrixLinearEqPred782 f (w * β a) ((q a).map (algebraMap W K))) → (∀ a, (q a).map (residue W) = 0) →
        ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.zmodZmodDef w = 0)
    (hT : ∀ v ∈ T W f β (n + 1), ∃ a ∈ T W f β n, ∃ b ∈ T W f β n, v = a + (X : (ResidueField W)[X]) • b)
    {x : L} (hx : x ∈ CombinatoricsGraphNs172 W f (n + 1)) (hl : ∀ a, ∃ P : W[X], IsMatrixLinearEqPred782 f (x * β a) (P.map (algebraMap W K))) :
    ∃ y ∈ CombinatoricsGraphNs172 W f n ⊔ (CombinatoricsGraphNs172 W f n).map (matrixLinearDef_944 W f), x - y ∈ CombinatoricsGraphNs172 W f (n + 1) ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.zmodZmodDef (x - y) = 0 := by
  choose P hP using hl
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, h_exists_hyp_268⟩ := hT _ (coeff_iff_lem_50.2 ⟨x, hx, P, hP, rfl⟩)
  obtain ⟨y, hy, ArtinGaloisNs1868, hPa, norm_sum_le_lem_4⟩ := coeff_iff_lem_50.1 hu
  obtain ⟨z, hz', PolynomialRingsNs1260, hPb, ev⟩ := coeff_iff_lem_50.1 core_arithmetic_eq_lem_15176
  have h_step_hyp_51786 : ∀ a, (P a).map (residue W) = (ArtinGaloisNs1868 a).map (residue W) + X * (PolynomialRingsNs1260 a).map (residue W) := fun a => by
    have := congrFun h_exists_hyp_268 a
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_sum_le_lem_4, ev] at this
    exact this
  obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := matrix_linear_prop_lem_1828 β hP hPa hPb h_step_hyp_51786
  have hw : x - (y + f * z) ∈ CombinatoricsGraphNs172 W f (n + 1) :=
    sub_mem hx (add_mem (artin_galois_le_lem_2998 W f linear_recurrence_eq_lem_96 hy) (artin_galois_mem_lem_98 W f linear_recurrence_eq_lem_96 hfc hz'))
  refine ⟨y + f * z, Submodule.add_mem_sup hy ?_, hw, hz _ ((artin_galois_iff_lem_266 W f).1 hw).2 q hq polynomial_rings_eq_lem_1442⟩
  exact Submodule.mem_map.2 ⟨z, hz', matrix_linear_mem_lem_352 W f z⟩

theorem submodule_mem_lem_218 {A : Subring L} (G : Submodule A L) {c x : L} (hc : c ∈ A) (hx : x ∈ G) : c * x ∈ G :=
  G.smul_mem ⟨c, hc⟩ hx

theorem matrix_linear_mem_of_submodule_lem_78 {W : ValuationSubring K} {f : L} (S : ℕ → Submodule W L) (mono : ∀ n, S n ≤ S (n + 1)) {n₀ : ℕ}
    (step : ∀ n, n₀ ≤ n → S (n + 1) ≤ S n ⊔ (S n).map (matrixLinearDef_944 W f)) {r : ℕ} {e : Fin r → L}
    (he : ∀ x ∈ S n₀, ArtinGaloisNs544 W.toSubring e x) (G : Submodule (gen W.toSubring {f}) L) (hG : ∀ j, e j ∈ G) :
    ∀ m, ∀ x ∈ S m, x ∈ G := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → S m ≤ S n := fun hmn => monotone_nat_of_le_succ mono hmn
  have base : ∀ x ∈ S n₀, x ∈ G := fun x hx => by
    obtain ⟨a, ha, hx⟩ := he x hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact submodule_mem_lem_218 G (core_arithmetic_iff_lem_466 (ha j)) (hG j)
  intro m
  induction m with
  | zero => exact fun x hx => base x (hmono (Nat.zero_le _) hx)
  | succ m ih =>
    intro x hx
    by_cases hm : m + 1 ≤ n₀
    · exact base x (hmono hm hx)
    · obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.1 (step m (by omega) hx)
      obtain ⟨z', hz', e2⟩ := Submodule.mem_map.1 hz
      rw [← e1, ← e2, matrix_linear_mem_lem_352]
      exact G.add_mem (ih y hy) (submodule_mem_lem_218 G (witt_subspace_mem_lem_370 (Set.mem_singleton f)) (ih z' hz'))

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
