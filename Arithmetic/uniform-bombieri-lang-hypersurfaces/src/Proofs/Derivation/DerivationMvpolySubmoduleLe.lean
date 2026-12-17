import Proofs.MvPolynomial.MvpolySubmoduleAevalDefs
import Proofs.Derivation.DerivationMvpolySubmodule6
import Proofs.IntermediateField.IntermediateFieldKaehlerFinrankEq

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : AuxNs400 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem aux_le_lem_6770 (Y : AuxNs400 k K) (b c : Fin (Y.M + 1)) {r : K} (hr : r ∈ Y.aux_sym_7565 b) :
    ∃ T : ℕ, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * r ∈ Y.aux_sym_7565 c := by
  have hq : Y.x b / Y.x c ∈ Y.aux_sym_7565 c := aux_mem_lem_2352 Y c b
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, fun e he => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    have : (Y.x b / Y.x c) ^ (e + 1) * (Y.x i / Y.x b) = (Y.x b / Y.x c) ^ e * (Y.x i / Y.x c) := by
      rw [pow_succ]
      field_simp
    rw [this]
    exact mul_mem (pow_mem hq e) (aux_mem_lem_2352 Y c i)
  | algebraMap r => exact ⟨0, fun e _ => mul_mem (pow_mem hq e) (Subalgebra.algebraMap_mem _ r)⟩
  | add x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨aux_sym_1183, h2⟩ := hy
    exact ⟨max T1 aux_sym_1183, fun e he => by
      rw [mul_add]
      exact add_mem (h1 e (le_of_max_le_left he)) (h2 e (le_of_max_le_right he))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨aux_sym_1183, h2⟩ := hy
    refine ⟨T1 + aux_sym_1183, fun e he => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
    have : (Y.x b / Y.x c) ^ (T1 + aux_sym_1183 + m) * (x * y) =
        ((Y.x b / Y.x c) ^ (T1 + m) * x) * ((Y.x b / Y.x c) ^ aux_sym_1183 * y) := by ring
    rw [this]
    exact mul_mem (h1 _ (by omega)) (h2 _ le_rfl)

private theorem mem_of_submodule_lem_6 {c : Fin (Y.M + 1)} {N : Submodule (Y.aux_sym_7565 c) K} {r w : K}
    (hr : r ∈ Y.aux_sym_7565 c) (hw : w ∈ N) : r * w ∈ N :=
  N.smul_mem ⟨r, hr⟩ hw

theorem aux_lem_22918 (Y : AuxNs400 k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.aux_sym_7565 b) := by
  have : Algebra.FiniteType k (Y.aux_sym_7565 b) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)
  exact Algebra.FiniteType.isNoetherianRing k _

theorem aux_lem_6355 (b : Fin (Y.M + 1)) : (mvpolySubmoduleDef_6 Y₀ Y g d (b₀ b) b).FG :=
  Submodule.fg_span (Set.finite_range _)

theorem aux_mem_lem_1407 (hS : AuxNs1802 Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ mvpolySubmoduleDef_6 Y₀ Y g d (b₀ b) b,
      ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ mvpolySubmoduleDef_6 Y₀ Y g d (b₀ c) c := by
  intro w hw
  have hq : Y.x b / Y.x c ∈ Y.aux_sym_7565 c := aux_mem_lem_2352 Y c b
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with h_step_44124
  have hρ : ρ ∈ Y.aux_sym_7565 b := hS.aux_sym_2419 b (pow_mem (aux_mem_lem_2352 Y₀ (b₀ b) (b₀ c)) d)
  have hgen : ∀ l, mvpolyAevalDef_106 Y₀ g d (b₀ b) l = ρ * mvpolyAevalDef_106 Y₀ g d (b₀ c) l := by
    intro l
    have h1 := Y₀.x_ne (b₀ b)
    have h2 := Y₀.x_ne (b₀ c)
    simp only [mvpolyAevalDef_106, h_step_44124, div_pow]
    field_simp
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨T, hT⟩ := aux_le_lem_6770 Y b c hρ
    refine ⟨T, ?_⟩
    rw [hgen, smul_eq_mul, ← mul_assoc]
    exact mem_of_submodule_lem_6 (hT T le_rfl) (Submodule.subset_span ⟨l, rfl⟩)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    refine ⟨e1 + e2, ?_⟩
    have : (Y.x b / Y.x c) ^ (e1 + e2) • (x + y) =
        (Y.x b / Y.x c) ^ e2 * ((Y.x b / Y.x c) ^ e1 • x) +
          (Y.x b / Y.x c) ^ e1 * ((Y.x b / Y.x c) ^ e2 • y) := by
      simp only [smul_eq_mul]; ring
    rw [this]
    exact add_mem (mem_of_submodule_lem_6 (pow_mem hq _) h1) (mem_of_submodule_lem_6 (pow_mem hq _) h2)
  | smul a x _ hx =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨T, hT⟩ := aux_le_lem_6770 Y b c a.2
    refine ⟨e + T, ?_⟩
    have : (Y.x b / Y.x c) ^ (e + T) • (a • x) =
        ((Y.x b / Y.x c) ^ T * (a : K)) * ((Y.x b / Y.x c) ^ e • x) := by
      simp only [smul_eq_mul, Subalgebra.smul_def]; ring
    rw [this]
    exact mem_of_submodule_lem_6 (hT T le_rfl) he

private theorem le_of_finset_lem_23 {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ T, ∀ e, T ≤ e → P i e) : ∃ T, ∀ i ∈ S, ∀ e, T ≤ e → P i e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨T1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨aux_sym_1183, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max T1 aux_sym_1183, fun i hi e he => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1 e (le_of_max_le_left he)
    · exact h2 i hi e (le_of_max_le_right he)

private theorem of_submodule_linear_map_lem {ι M : Type} [Finite ι] [AddCommGroup M] {b : Fin (Y.M + 1)}
    [Module (Y.aux_sym_7565 b) M] (N : Submodule (Y.aux_sym_7565 b) M) (φ : M →ₗ[Y.aux_sym_7565 b] (ι → K))
    (hφ : Function.Injective φ) (hN : ∀ w ∈ N, ∀ i, φ w i ∈ Y.aux_sym_7565 b) : N.FG := by
  have := aux_lem_22918 Y b
  let ψ : (ι → Y.aux_sym_7565 b) →ₗ[Y.aux_sym_7565 b] (ι → K) :=
    LinearMap.pi fun i => Algebra.linearMap (Y.aux_sym_7565 b) K ∘ₗ LinearMap.proj i
  have hfg : (LinearMap.range ψ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.finite_def.mp inferInstance).map ψ
  have := isNoetherian_of_fg_of_noetherian _ hfg
  refine Submodule.fg_of_fg_map_injective φ hφ (isNoetherian_submodule.mp this _ ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨fun i => ⟨φ w i, hN w hw i⟩, funext fun i => rfl⟩

private theorem iff_of_submodule_lem_10 {b : Fin (Y.M + 1)} {J : Submodule (Y.aux_sym_7565 b) K} {w : derivationDef_118 k K} :
    w ∈ aux_sym_8051 Y b J ↔ (∀ a ∈ Y.aux_sym_7565 b, w.1 a ∈ Y.aux_sym_7565 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.aux_sym_7565 b := Iff.rfl

private theorem iff_of_submodule_lem_14 {b : Fin (Y.M + 1)} {N : Submodule (Y.aux_sym_7565 b) (derivationDef_118 k K)}
    {ω : Module.Dual K (derivationDef_118 k K)} : ω ∈ aux_decl_939 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.aux_sym_7565 b := Iff.rfl

private def linearMapSubalgebraOptionDef (Y : AuxNs400 k K) (b : Fin (Y.M + 1)) :
    derivationDef_118 k K →ₗ[Y.aux_sym_7565 b] (Option (Fin (Y.M + 1)) → K) where
  toFun w o := o.elim (w.2 + w.1 (Y.x b) / Y.x b) fun i => w.1 (Y.x i / Y.x b)
  map_add' w w' := by
    funext o
    cases o with
    | none => simp [add_div]; ring
    | some i => simp
  map_smul' a w := by
    funext o
    cases o with
    | none => simp [Subalgebra.smul_def]; ring
    | some i => simp [Subalgebra.smul_def]

private theorem aux_injective_lem_390 (Y : AuxNs400 k K) (b : Fin (Y.M + 1)) :
    Function.Injective (linearMapSubalgebraOptionDef Y b) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 : ∀ i, w.1 (Y.x i / Y.x b) = 0 := fun i => congrFun hw (some i)
  have hA : Set.EqOn w.1 0 (Y.aux_sym_7565 b : Set K) :=
    Derivation.eqOn_adjoin (D1 := w.1) (D2 := 0) (s := Set.range fun i => Y.x i / Y.x b)
      (by rintro _ ⟨i, rfl⟩; simpa using h1 i)
  have hD : w.1 = 0 := by
    have := AuxNs4058.aux_lem_4906 Y b
    ext y
    obtain ⟨x, t, -, rfl⟩ := IsFractionRing.div_surjective (A := Y.aux_sym_7565 b) y
    have hx : w.1 (x : K) = 0 := by simpa using hA x.2
    have ht : w.1 (t : K) = 0 := by simpa using hA t.2
    simp [Derivation.leibniz_div, hx, ht]
  have h2 : w.2 + w.1 (Y.x b) / Y.x b = 0 := congrFun hw none
  rw [hD] at h2
  simp only [Derivation.zero_apply, zero_div, add_zero] at h2
  exact Prod.ext hD h2

theorem aux_lem_32491 (b : Fin (Y.M + 1)) : (mvpolySubmoduleDef_5 Y₀ Y g d b₀ b).FG := by
  refine of_submodule_linear_map_lem _ (linearMapSubalgebraOptionDef Y b) (aux_injective_lem_390 Y b) fun w hw o => ?_
  obtain ⟨hA, -, hE⟩ := iff_of_submodule_lem_10.mp hw
  cases o with
  | none => exact hE
  | some i => exact hA _ (aux_mem_lem_2352 Y b i)

theorem aux_mem_lem_629 (hS : AuxNs1802 Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ c := by
  intro w hw
  obtain ⟨hA, aux_sym_5952, hE⟩ := iff_of_submodule_lem_10.mp hw
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.aux_sym_7565 c := aux_mem_lem_2352 Y c b
  have hα : Y.x c / Y.x b ∈ Y.aux_sym_7565 b := aux_mem_lem_2352 Y b c
  set D := w.1 with h_step_7547
  have aux_sym_2577 : ∀ i ∈ (Finset.univ : Finset (Fin (Y.M + 1))), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) ∈ Y.aux_sym_7565 c := by
    intro i _
    have hi := aux_mem_lem_2352 Y b i
    obtain ⟨T1, h1⟩ := aux_le_lem_6770 Y b c (mul_mem hi (hA _ hα))
    obtain ⟨aux_sym_1183, h2⟩ := aux_le_lem_6770 Y b c (hA _ hi)
    refine ⟨max T1 aux_sym_1183, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) = (Y.x b / Y.x c) ^ (e + 1) * D (Y.x i / Y.x b) -
        (Y.x b / Y.x c) ^ (e + 2) * ((Y.x i / Y.x b) * D (Y.x c / Y.x b)) := by
      rw [pow_add _ e 1, pow_add _ e 2]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact sub_mem (h2 _ (by omega)) (h1 _ (by omega))
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with h_step_44124
  have hρ : ρ ∈ Y.aux_sym_7565 b := hS.aux_sym_2419 b (pow_mem (aux_mem_lem_2352 Y₀ (b₀ b) (b₀ c)) d)
  have h_step_39170 : ρ⁻¹ ∈ Y.aux_sym_7565 c := by
    rw [h_step_44124, ← inv_pow, inv_div]
    exact hS.aux_sym_2419 c (pow_mem (aux_mem_lem_2352 Y₀ (b₀ c) (b₀ b)) d)
  have hgen : ∀ l, mvpolyAevalDef_106 Y₀ g d (b₀ c) l = mvpolyAevalDef_106 Y₀ g d (b₀ b) l / ρ := by
    intro l
    have := Y₀.x_ne (b₀ b)
    have := Y₀.x_ne (b₀ c)
    simp only [mvpolyAevalDef_106, h_step_44124, div_pow]
    field_simp
  have h_step_25516 : ρ ≠ 0 := pow_ne_zero _ (div_ne_zero (Y₀.x_ne _) (Y₀.x_ne _))
  have aux_sym_8847 : ∀ l ∈ (Finset.univ : Finset (Fin s)), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (mvpolyAevalDef_106 Y₀ g d (b₀ c) l) ∈ mvpolySubmoduleDef_6 Y₀ Y g d (b₀ c) c := by
    intro l _
    have hfb : mvpolyAevalDef_106 Y₀ g d (b₀ b) l ∈ mvpolySubmoduleDef_6 Y₀ Y g d (b₀ b) b :=
      Submodule.subset_span ⟨l, rfl⟩
    have hfc : mvpolyAevalDef_106 Y₀ g d (b₀ c) l ∈ mvpolySubmoduleDef_6 Y₀ Y g d (b₀ c) c :=
      Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨e1, he1⟩ := aux_mem_lem_1407 hS b c _ (aux_sym_5952 _ hfb)
    obtain ⟨T, hT⟩ := aux_le_lem_6770 Y b c (hA _ hρ)
    refine ⟨max e1 T, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (mvpolyAevalDef_106 Y₀ g d (b₀ c) l) =
        ρ⁻¹ * ((Y.x b / Y.x c) ^ (e - e1) *
          ((Y.x b / Y.x c) ^ e1 • D (mvpolyAevalDef_106 Y₀ g d (b₀ b) l))) -
        ((Y.x b / Y.x c) ^ e * D ρ * ρ⁻¹) * mvpolyAevalDef_106 Y₀ g d (b₀ c) l := by
      rw [smul_eq_mul, ← mul_assoc ((Y.x b / Y.x c) ^ (e - e1)), ← pow_add,
        Nat.sub_add_cancel (le_of_max_le_left he), hgen, Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    rw [this]
    exact sub_mem (mem_of_submodule_lem_6 h_step_39170 (mem_of_submodule_lem_6 (pow_mem hq _) he1))
      (mem_of_submodule_lem_6 (mul_mem (hT e (le_of_max_le_right he)) h_step_39170) hfc)
  have aux_sym_1216 : ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) ∈ Y.aux_sym_7565 c := by
    obtain ⟨T1, h1⟩ := aux_le_lem_6770 Y b c hE
    obtain ⟨aux_sym_1183, h2⟩ := aux_le_lem_6770 Y b c (hA _ hα)
    refine ⟨max T1 aux_sym_1183, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) =
        (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x b) / Y.x b) +
          (Y.x b / Y.x c) ^ (e + 1) * D (Y.x c / Y.x b) := by
      rw [pow_add _ e 1]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact add_mem (h1 _ (le_of_max_le_left he)) (h2 _ (by omega))
  obtain ⟨aux_sym_9778, h_step_8167⟩ := le_of_finset_lem_23 _ _ aux_sym_2577
  obtain ⟨aux_sym_5197, h_step_39657⟩ := le_of_finset_lem_23 _ _ aux_sym_8847
  obtain ⟨aux_sym_8464, h_step_45494⟩ := aux_sym_1216
  obtain ⟨E, h_step_7257, h_step_21099, h_step_20001⟩ : ∃ E, aux_sym_9778 ≤ E ∧ aux_sym_5197 ≤ E ∧ aux_sym_8464 ≤ E :=
    ⟨max aux_sym_9778 (max aux_sym_5197 aux_sym_8464), by omega, by omega, by omega⟩
  have h_step_30459 : ∀ a ∈ Y.aux_sym_7565 c, (Y.x b / Y.x c) ^ E * D a ∈ Y.aux_sym_7565 c := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h_step_8167 i (Finset.mem_univ _) E h_step_7257
    | algebraMap r => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have : (Y.x b / Y.x c) ^ E * D (x * y) =
          x * ((Y.x b / Y.x c) ^ E * D y) + y * ((Y.x b / Y.x c) ^ E * D x) := by
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  have h_step_21458 : ∀ h ∈ mvpolySubmoduleDef_6 Y₀ Y g d (b₀ c) c,
      (Y.x b / Y.x c) ^ E * D h ∈ mvpolySubmoduleDef_6 Y₀ Y g d (b₀ c) c := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact h_step_39657 l (Finset.mem_univ _) E h_step_21099
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | smul r x hx' hx =>
      have : (Y.x b / Y.x c) ^ E * D (r • x) =
          (r : K) * ((Y.x b / Y.x c) ^ E * D x) + ((Y.x b / Y.x c) ^ E * D r) * x := by
        rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (mem_of_submodule_lem_6 r.2 hx) (mem_of_submodule_lem_6 (h_step_30459 _ r.2) hx')
  refine ⟨E, iff_of_submodule_lem_10.mpr ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩⟩
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using h_step_30459 a ha
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using h_step_21458 h hh
  · simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, ← mul_add]
    exact h_step_45494 E h_step_20001

theorem aux_lem_3362 [CharZero k] (hS : AuxNs1802 Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) :
    (submoduleDef_49 Y₀ Y g d b₀ b).FG := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Y.aux_sym_7565 b)
  obtain ⟨z, a, l, hloc⟩ := hS.aux_sym_4632 b ⟨m, hm.isPrime⟩ hm
  obtain ⟨D, v, -, -, -, -, ht, -⟩ :=
    derivation_eq_lem_36 hS.trdeg hloc
  choose t aux_sym_9449 ht using ht
  have htne : ∀ j, (t j : K) ≠ 0 := fun j h => aux_sym_9449 j (by
    rw [show t j = 0 from Subtype.ext h]
    exact Submodule.zero_mem _)
  let φ : Module.Dual K (derivationDef_118 k K) →ₗ[Y.aux_sym_7565 b] (Fin (n + 1) → K) :=
    { toFun := fun ω j => ω ((t j : K) • v j)
      map_add' := fun ω ω' => by funext j; simp [mul_add]
      map_smul' := fun r ω => by funext j; simp [Subalgebra.smul_def, mul_left_comm] }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ω hω
    refine v.ext fun j => ?_
    have h := congrFun hω j
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, Pi.zero_apply] at h
    simpa [htne j] using h
  exact of_submodule_linear_map_lem _ φ hφ fun ω hω j => (iff_of_submodule_lem_14.mp hω) _ (ht j)

theorem aux_mem_lem_2434 (hS : AuxNs1802 Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ ω ∈ submoduleDef_49 Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • ω ∈ submoduleDef_49 Y₀ Y g d b₀ c := by
  intro ω hω
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.aux_sym_7565 c := aux_mem_lem_2352 Y c b
  have key : ∀ w ∈ mvpolySubmoduleDef_5 Y₀ Y g d b₀ c,
      ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * ω w ∈ Y.aux_sym_7565 c := by
    intro w hw
    obtain ⟨e1, he1⟩ := aux_mem_lem_629 hS c b w hw
    have ha : (Y.x c / Y.x b) ^ e1 * ω w ∈ Y.aux_sym_7565 b := by
      simpa [map_smul] using (iff_of_submodule_lem_14.mp hω) _ he1
    obtain ⟨T, hT⟩ := aux_le_lem_6770 Y b c ha
    refine ⟨T, fun e he => ?_⟩
    have h := hT (e + e1) (by omega)
    have : (Y.x b / Y.x c) ^ (e + e1) * ((Y.x c / Y.x b) ^ e1 * ω w) =
        (Y.x b / Y.x c) ^ e * ω w := by
      rw [pow_add, mul_assoc, ← mul_assoc ((Y.x b / Y.x c) ^ e1), ← mul_pow,
        div_mul_div_cancel₀ hc, div_self hb, one_pow, one_mul]
    rwa [this] at h
  obtain ⟨G, hG⟩ := aux_lem_32491 (Y₀ := Y₀) (g := g) (d := d) (b₀ := b₀) c
  obtain ⟨T, hT⟩ := le_of_finset_lem_23 G
    (fun w e => (Y.x b / Y.x c) ^ e * ω w ∈ Y.aux_sym_7565 c)
    fun w hw => key w (hG ▸ Submodule.subset_span hw)
  refine ⟨T, iff_of_submodule_lem_14.mpr fun w hw => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul]
  rw [← hG] at hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hT x hx T le_rfl
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_mem r.2 hx

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
