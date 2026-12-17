import Proofs.IntermediateField.IntermediateFieldPolySubmodule9

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs3682
open aux_sym_6463.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem poly_alg_hom_eq_of_coeff_lem {W : ValuationSubring K} {q : K[X]} (hq : ∀ n, q.coeff n ∈ W) :
    ∃ P : W[X], P.map (algebraMap W K) = q :=
  (mem_lifts q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hq n⟩, rfl⟩)

theorem of_poly_lem_124 (f : L) {x y : L} {p q : K[X]} (hp : polyTraceAevalDef f x p) (hq : polyTraceAevalDef f y q) :
    polyTraceAevalDef f (x - y) (p - q) := by
  rw [polyTraceAevalDef, map_sub, AddSubgroupClass.coe_sub, hp, hq, map_sub]

def linearMapDef_81 (W : ValuationSubring K) (f : L) : L →ₗ[W] L where
  toFun x := f * x
  map_add' := mul_add f
  map_smul' c x := by change f * ((c : K) • x) = (c : K) • (f * x); rw [mul_smul_comm]

theorem aux_eq_lem_2283 (W : ValuationSubring K) (f x : L) : linearMapDef_81 W f x = f * x := rfl

theorem aux_eq_lem_16133 {W : ValuationSubring K} {a : K} (ha : a ∈ W) (x : L) : (⟨a, ha⟩ : W) • x = a • x := rfl

theorem aux_lem_26047 (W : ValuationSubring K) {r : ℕ} (e : Fin r → L) (j : Fin r) : AuxNs1362 W.toSubring e (e j) := by
  classical
  exact ⟨Pi.single j 1, fun i => by by_cases hij : i = j <;> simp [hij], by simp [Pi.single_apply]⟩

theorem of_submodule_lem_37 {W : ValuationSubring K} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, AuxNs1362 W.toSubring e x ↔ x ∈ S) : S.FG := by
  have h_step_26873 : S = Submodule.span W (Set.range e) := by
    refine le_antisymm (fun x hx => ?_)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (he _).1 (aux_lem_26047 W e j)))
    obtain ⟨a, ha, hx⟩ := (he x).2 hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← aux_eq_lem_16133 (W := W) (ha j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [h_step_26873]
  exact Submodule.fg_span (Set.finite_range e)

theorem mem_of_submodule_lin_indep_lem_2 {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, AuxNs1362 W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ aux_decl_481 W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : aux_decl_481 W f) => V.1.aux_sym_27 (e i)))
    {w : L} (hw : w ∈ S) (h0 : ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 w = 0) : w ∈ maximalIdeal W • S := by
  have aux_sym_10470 : ∀ j, e j ∈ S := fun j => (he _).1 (aux_lem_26047 W e j)
  obtain ⟨a, ha, hwa⟩ := (he w).2 hw
  have ha' : ∀ j, a j ∈ W := ha
  have ha0 : ∀ j, residue W ⟨a j, ha' j⟩ = 0 := by
    refine Fintype.linearIndependent_iff.1 hli (fun j => residue W ⟨a j, ha' j⟩) ?_
    funext V
    rw [Finset.sum_apply, Pi.zero_apply, ← h0 V.1 V.2, hwa]
    have hmem : ∀ j ∈ Finset.univ, a j • e j ∈ V.1.V := fun j _ => by
      rw [Algebra.smul_def]; exact mul_mem ((V.1.above (a j)).2 (ha' j)) (hS _ (aux_sym_10470 j) V.1 V.2)
    rw [(sum_lem_128 V.1 _ _ hmem).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_step_54970 := hS _ (aux_sym_10470 j) V.1 V.2
    rw [Pi.smul_apply, Algebra.smul_def (a j), V.1.aux_sym_6601 ((V.1.above (a j)).2 (ha' j)) h_step_54970]
    rw [show algebraMap K L (a j) = algebraMap K L ((⟨a j, ha' j⟩ : W) : K) from rfl, V.1.aux_sym_4371,
      ← Algebra.smul_def]
  rw [hwa]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← aux_eq_lem_16133 (W := W) (ha' j)]
  exact Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (ha0 j)) (aux_sym_10470 j)

theorem le_of_submodule_lin_indep_lem_3 {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S N : Submodule W L}
    (he : ∀ x, AuxNs1362 W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ aux_decl_481 W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : aux_decl_481 W f) => V.1.aux_sym_27 (e i)))
    (hN : ∀ x ∈ S, ∃ y ∈ N, x - y ∈ S ∧ ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 (x - y) = 0) : S ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal W) (of_submodule_lem_37 he)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun x hx => ?_
  obtain ⟨y, hy, h1, h2⟩ := hN x hx
  have ex : x = y + (x - y) := by ring
  rw [ex]
  exact Submodule.add_mem_sup hy (mem_of_submodule_lin_indep_lem_2 he hS hli h1 h2)

theorem poly_alg_hom_eq_zero_lem_6 {W : ValuationSubring K} {f : L} {d : ℕ} (β : Fin d → L) {x y z : L} {P aux_sym_6463 aux_sym_5800 : Fin d → W[X]}
    (hP : ∀ a, polyTraceAevalDef f (x * β a) ((P a).map (algebraMap W K)))
    (hPa : ∀ a, polyTraceAevalDef f (y * β a) ((aux_sym_6463 a).map (algebraMap W K)))
    (hPb : ∀ a, polyTraceAevalDef f (z * β a) ((aux_sym_5800 a).map (algebraMap W K)))
    (h_step_31253 : ∀ a, (P a).map (residue W) = (aux_sym_6463 a).map (residue W) + X * (aux_sym_5800 a).map (residue W)) :
    ∃ q : Fin d → W[X], (∀ a, polyTraceAevalDef f ((x - (y + f * z)) * β a) ((q a).map (algebraMap W K))) ∧
      ∀ a, (q a).map (residue W) = 0 := by
  refine ⟨fun a => P a - (aux_sym_6463 a + X * aux_sym_5800 a), fun a => ?_, fun a => ?_⟩
  · have e : (x - (y + f * z)) * β a = x * β a - (y * β a + f * (z * β a)) := by ring
    rw [e]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    exact of_poly_lem_124 f (hP a) (of_poly_lem_192 f (hPa a) (of_poly_lem_177 f (hPb a)))
  · simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    rw [h_step_31253 a, sub_self]

theorem aux_sym_5469 {W : ValuationSubring K} {f : L} {d : ℕ} {β : Basis (Fin d) K⟮f⟯ L} {n : ℕ} {v} :
    v ∈ T W f β n ↔ ∃ x ∈ aux_sym_1595 W f n, ∃ P : Fin d → W[X],
      (∀ a, polyTraceAevalDef f (x * β a) ((P a).map (algebraMap W K))) ∧ v = fun a => (P a).map (residue W) := Iff.rfl

theorem approx [IsAlgClosed K] [aux_sym_6047 K L] {W : ValuationSubring K} {f : L} {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)
    (aux_sym_1305 : f ≠ 0) (hfc : ∀ V ∈ aux_decl_481 W f, f ∈ V.V) {n : ℕ}
    (hz : ∀ w, (∀ V ∈ aux_decl_481 W f, w ∈ V.V) → ∀ q : Fin d → W[X],
      (∀ a, polyTraceAevalDef f (w * β a) ((q a).map (algebraMap W K))) → (∀ a, (q a).map (residue W) = 0) →
        ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 w = 0)
    (hT : ∀ v ∈ T W f β (n + 1), ∃ a ∈ T W f β n, ∃ b ∈ T W f β n, v = a + (X : (ResidueField W)[X]) • b)
    {x : L} (hx : x ∈ aux_sym_1595 W f (n + 1)) (hl : ∀ a, ∃ P : W[X], polyTraceAevalDef f (x * β a) (P.map (algebraMap W K))) :
    ∃ y ∈ aux_sym_1595 W f n ⊔ (aux_sym_1595 W f n).map (linearMapDef_81 W f), x - y ∈ aux_sym_1595 W f (n + 1) ∧ ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 (x - y) = 0 := by
  choose P hP using hl
  obtain ⟨u, hu, v, aux_sym_6589, h_step_31253⟩ := hT _ (aux_sym_5469.2 ⟨x, hx, P, hP, rfl⟩)
  obtain ⟨y, hy, aux_sym_6463, hPa, aux_sym_538⟩ := aux_sym_5469.1 hu
  obtain ⟨z, hz', aux_sym_5800, hPb, ev⟩ := aux_sym_5469.1 aux_sym_6589
  have h_step_45849 : ∀ a, (P a).map (residue W) = (aux_sym_6463 a).map (residue W) + X * (aux_sym_5800 a).map (residue W) := fun a => by
    have := congrFun h_step_31253 a
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_sym_538, ev] at this
    exact this
  obtain ⟨q, hq, aux_sym_2439⟩ := poly_alg_hom_eq_zero_lem_6 β hP hPa hPb h_step_45849
  have hw : x - (y + f * z) ∈ aux_sym_1595 W f (n + 1) :=
    sub_mem hx (add_mem (aux_sym_8777 W f aux_sym_1305 hy) (aux_mem_lem_161 W f aux_sym_1305 hfc hz'))
  refine ⟨y + f * z, Submodule.add_mem_sup hy ?_, hw, hz _ ((aux_iff_lem_733 W f).1 hw).2 q hq aux_sym_2439⟩
  exact Submodule.mem_map.2 ⟨z, hz', aux_eq_lem_2283 W f z⟩

theorem aux_mem_lem_1253 {A : Subring L} (G : Submodule A L) {c x : L} (hc : c ∈ A) (hx : x ∈ G) : c * x ∈ G :=
  G.smul_mem ⟨c, hc⟩ hx

theorem mem_of_submodule_lem_40 {W : ValuationSubring K} {f : L} (S : ℕ → Submodule W L) (mono : ∀ n, S n ≤ S (n + 1)) {n₀ : ℕ}
    (step : ∀ n, n₀ ≤ n → S (n + 1) ≤ S n ⊔ (S n).map (linearMapDef_81 W f)) {r : ℕ} {e : Fin r → L}
    (he : ∀ x ∈ S n₀, AuxNs1362 W.toSubring e x) (G : Submodule (gen W.toSubring {f}) L) (hG : ∀ j, e j ∈ G) :
    ∀ m, ∀ x ∈ S m, x ∈ G := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → S m ≤ S n := fun hmn => monotone_nat_of_le_succ mono hmn
  have base : ∀ x ∈ S n₀, x ∈ G := fun x hx => by
    obtain ⟨a, ha, hx⟩ := he x hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact aux_mem_lem_1253 G (alg_hom_mem_of_subring_lem (ha j)) (hG j)
  intro m
  induction m with
  | zero => exact fun x hx => base x (hmono (Nat.zero_le _) hx)
  | succ m ih =>
    intro x hx
    by_cases hm : m + 1 ≤ n₀
    · exact base x (hmono hm hx)
    · obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.1 (step m (by omega) hx)
      obtain ⟨z', hz', e2⟩ := Submodule.mem_map.1 hz
      rw [← e1, ← e2, aux_eq_lem_2283]
      exact G.add_mem (ih y hy) (aux_mem_lem_1253 G (aux_sym_6336 (Set.mem_singleton f)) (ih z' hz'))

end aux_sym_5167.AuxNs99.AuxNs3682
