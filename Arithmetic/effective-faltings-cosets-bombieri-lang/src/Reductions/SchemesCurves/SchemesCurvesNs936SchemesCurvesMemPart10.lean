import Mathlib

namespace SchemesCurvesNs936

theorem schemes_curves_mem_of_ideal_lem_112 {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (D : Derivation k S S) {G : Set S} {T : Ideal S} (h_step_hyp_14776 : Ideal.span G ≤ T)
    (hD : ∀ g ∈ G, D g ∈ T) {x : S} (hx : x ∈ Ideal.span G) : D x ∈ T := by
  induction hx using Submodule.span_induction with
  | mem g hg => exact hD g hg
  | zero => simp
  | add a b _ _ iha ihb => simpa using Submodule.add_mem T iha ihb
  | smul a b hb ihb =>
      have hb' : b ∈ T := h_step_hyp_14776 hb
      have hD' : D (a • b) = a • D b + b • D a := by
        rw [smul_eq_mul, D.leibniz]
      rw [hD', smul_eq_mul, smul_eq_mul]
      exact Submodule.add_mem T (Ideal.mul_mem_left T a ihb) (Ideal.mul_mem_right (D a) T hb')

def idealIdealDef_28 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x}

private theorem ideal_abs_exists_lem_28 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    idealIdealDef_28 k J = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl

theorem schemes_curves_le_of_ideal_lem_54 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : J ≤ idealIdealDef_28 k J := by
  rw [ideal_abs_exists_lem_28]
  exact le_sup_left

theorem schemes_curves_mem_of_ideal_lem_52 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) {x : S} (hx : x ∈ J) :
    D x ∈ idealIdealDef_28 k J := by
  rw [ideal_abs_exists_lem_28]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, x, hx, rfl⟩)

theorem schemes_curves_mem_of_ideal_lem_114 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    idealIdealDef_28 k J ≤ K ↔ J ≤ K ∧ ∀ D : Derivation k S S, ∀ x ∈ J, D x ∈ K := by
  rw [ideal_abs_exists_lem_28, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D x hx => h2 ⟨D, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, y, hy, rfl⟩
    exact h2 D y hy

theorem ideal_mono_prop_lem (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    Monotone (idealIdealDef_28 k : Ideal S → Ideal S) := by
  intro I J h
  rw [schemes_curves_mem_of_ideal_lem_114]
  exact ⟨h.trans (schemes_curves_le_of_ideal_lem_54 k J), fun D x hx => schemes_curves_mem_of_ideal_lem_52 k J D (h hx)⟩

theorem schemes_curves_le_of_ideal_lem_48 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I J : Ideal S} (h : I ≤ J) : idealIdealDef_28 k I ≤ idealIdealDef_28 k J :=
  ideal_mono_prop_lem k h

theorem ideal_eq_lem_376 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    idealIdealDef_28 k (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (schemes_curves_le_of_ideal_lem_54 k ⊤)

theorem ideal_eq_lem_460 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    idealIdealDef_28 k (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [schemes_curves_mem_of_ideal_lem_114]
  refine ⟨le_rfl, fun D x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem schemes_curves_eq_of_ideal_lem_250 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) : idealIdealDef_28 k (I ⊔ J) = idealIdealDef_28 k I ⊔ idealIdealDef_28 k J := by
  refine le_antisymm ?_ (sup_le (ideal_mono_prop_lem k le_sup_left) (ideal_mono_prop_lem k le_sup_right))
  rw [schemes_curves_mem_of_ideal_lem_114]
  refine ⟨sup_le_sup (schemes_curves_le_of_ideal_lem_54 k I) (schemes_curves_le_of_ideal_lem_54 k J), ?_⟩
  intro D x hx
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  simp only [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (schemes_curves_mem_of_ideal_lem_52 k I D hy))
    (Submodule.mem_sup_right (schemes_curves_mem_of_ideal_lem_52 k J D hz))

theorem schemes_curves_le_of_ideal_lem_124 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {ι : Sort*} (J : ι → Ideal S) :
    idealIdealDef_28 k (⨆ i, J i) ≤ ⨆ i, idealIdealDef_28 k (J i) := by
  have h_mem_hyp_2074 : (⨆ i, J i) = Ideal.span (⋃ i, (J i : Set S)) := Submodule.iSup_eq_span J
  have hle : (⨆ i, J i) ≤ ⨆ i, idealIdealDef_28 k (J i) :=
    iSup_le fun i => (schemes_curves_le_of_ideal_lem_54 k (J i)).trans (le_iSup (fun j => idealIdealDef_28 k (J j)) i)
  rw [schemes_curves_mem_of_ideal_lem_114]
  refine ⟨hle, ?_⟩
  intro D x hx
  rw [h_mem_hyp_2074] at hx
  refine schemes_curves_mem_of_ideal_lem_112 D ?_ ?_ hx
  · rw [← h_mem_hyp_2074]
    exact hle
  · intro g hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    have hi' : g ∈ J i := hi
    exact le_iSup (fun j => idealIdealDef_28 k (J j)) i
      (schemes_curves_mem_of_ideal_lem_52 k (J i) D hi')

theorem ideal_abs_exists_lem_2 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (G : Set S) :
    idealIdealDef_28 k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ g ∈ G, D g = x} := by
  refine le_antisymm ?_ ?_
  · rw [schemes_curves_mem_of_ideal_lem_114]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine schemes_curves_mem_of_ideal_lem_112 D le_sup_left ?_ hx
    intro g hg
    exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, g, hg, rfl⟩)
  · refine sup_le (schemes_curves_le_of_ideal_lem_54 k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, g, hg, rfl⟩
    exact schemes_curves_mem_of_ideal_lem_52 k _ D (Ideal.subset_span hg)

private theorem schemes_curves_mem_of_ideal_submodule_lem {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_step_hyp_28558 : Set (Derivation k S S)) (J K : Ideal S)
    (h : ∀ D ∈ h_step_hyp_28558, ∀ x ∈ J, D x ∈ K) {D : Derivation k S S}
    (h_submodule_mem_hyp_80 : D ∈ Submodule.span S h_step_hyp_28558) : ∀ x ∈ J, D x ∈ K := by
  induction h_submodule_mem_hyp_80 using Submodule.span_induction with
  | mem D' hD' => exact h D' hD'
  | zero =>
      intro x _
      simp
  | add D1 D2 _ _ ih1 ih2 =>
      intro x hx
      simpa using Submodule.add_mem K (ih1 x hx) (ih2 x hx)
  | smul a D1 _ ih =>
      intro x hx
      have h2 : (a • D1) x = a * D1 x := by simp
      rw [h2]
      exact Ideal.mul_mem_left K a (ih x hx)

theorem ideal_abs_exists_of_submodule_lem_2 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_step_hyp_28558 : Set (Derivation k S S))
    (hD : Submodule.span S h_step_hyp_28558 = ⊤) (J : Ideal S) :
    idealIdealDef_28 k J = J ⊔ Ideal.span {x : S | ∃ D ∈ h_step_hyp_28558, ∃ y ∈ J, D y = x} := by
  refine le_antisymm ?_ ?_
  · rw [schemes_curves_mem_of_ideal_lem_114]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine schemes_curves_mem_of_ideal_submodule_lem h_step_hyp_28558 J _ ?_ ?_ x hx
    · intro D' hD' y hy
      exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', y, hy, rfl⟩)
    · rw [hD]
      exact Submodule.mem_top
  · refine sup_le (schemes_curves_le_of_ideal_lem_54 k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, y, hy, rfl⟩
    exact schemes_curves_mem_of_ideal_lem_52 k J D hy

theorem ideal_abs_exists_of_submodule_lem (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_step_hyp_28558 : Set (Derivation k S S))
    (hD : Submodule.span S h_step_hyp_28558 = ⊤) (G : Set S) :
    idealIdealDef_28 k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ h_step_hyp_28558, ∃ g ∈ G, D g = x} := by
  have key : ∀ D : Derivation k S S, D ∈ Submodule.span S h_step_hyp_28558 →
      ∀ y ∈ Ideal.span G,
        D y ∈ (Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ h_step_hyp_28558, ∃ g ∈ G, D g = x} : Ideal S) := by
    intro D h_submodule_mem_hyp_80
    induction h_submodule_mem_hyp_80 using Submodule.span_induction with
    | mem D' hD' =>
        intro y hy
        refine schemes_curves_mem_of_ideal_lem_112 D' le_sup_left ?_ hy
        intro g hg
        exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', g, hg, rfl⟩)
    | zero =>
        intro y _
        exact Submodule.zero_mem _
    | add D1 D2 _ _ ih1 ih2 =>
        intro y hy
        exact Submodule.add_mem _ (ih1 y hy) (ih2 y hy)
    | smul a D1 _ ih1 =>
        intro y hy
        exact Ideal.mul_mem_left _ a (ih1 y hy)
  refine le_antisymm ?_ ?_
  · rw [schemes_curves_mem_of_ideal_lem_114]
    refine ⟨le_sup_left, fun D y hy => ?_⟩
    refine key D ?_ y hy
    rw [hD]
    exact Submodule.mem_top
  · refine sup_le (schemes_curves_le_of_ideal_lem_54 k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, g, hg, rfl⟩
    exact schemes_curves_mem_of_ideal_lem_52 k _ D (Ideal.subset_span hg)

theorem schemes_curves_le_of_ideal_lem_148 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) :
    idealIdealDef_28 k (I * J) ≤ I * idealIdealDef_28 k J ⊔ J * idealIdealDef_28 k I := by
  rw [schemes_curves_mem_of_ideal_lem_114]
  constructor
  · rw [Ideal.mul_le]
    intro r hr s hs
    exact Submodule.mem_sup_left (Ideal.mul_mem_mul hr (schemes_curves_le_of_ideal_lem_54 k J hs))
  · intro D x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm n hn
      simp only [Derivation.leibniz, smul_eq_mul]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_sup_left
          (Ideal.mul_mem_mul hm (schemes_curves_mem_of_ideal_lem_52 k J D hn))
      · exact Submodule.mem_sup_right
          (Ideal.mul_mem_mul hn (schemes_curves_mem_of_ideal_lem_52 k I D hm))
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

private theorem schemes_curves_mem_of_ideal_lem_10 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n * idealIdealDef_28 k J := by
  intro n
  induction n with
  | zero =>
      intro x hx
      have hx' : x ∈ J := by simpa using hx
      have h := schemes_curves_mem_of_ideal_lem_52 k J D hx'
      simpa using h
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        have hL : D (a * b) = a * D b + b * D a := by
          rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        rw [hL]
        refine Submodule.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_mul ha (schemes_curves_mem_of_ideal_lem_52 k J D hb)
        · have h2 : b * D a ∈ J * (J ^ n * idealIdealDef_28 k J) :=
            Ideal.mul_mem_mul hb (ih a ha)
          have h3 : J * (J ^ n * idealIdealDef_28 k J) = J ^ (n + 1) * idealIdealDef_28 k J := by
            rw [← mul_assoc, pow_succ, mul_comm J (J ^ n)]
          rwa [h3] at h2
      · intro y z hy hz
        simpa using Submodule.add_mem _ hy hz

theorem schemes_curves_le_of_ideal_lem_100 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : idealIdealDef_28 k (J ^ (n + 1)) ≤ J ^ n * idealIdealDef_28 k J := by
  rw [schemes_curves_mem_of_ideal_lem_114]
  refine ⟨?_, ?_⟩
  · rw [pow_succ]
    exact Ideal.mul_le.mpr fun a ha b hb => Ideal.mul_mem_mul ha (schemes_curves_le_of_ideal_lem_54 k J hb)
  · intro D x hx
    exact schemes_curves_mem_of_ideal_lem_10 k J D n x hx

private theorem schemes_curves_mem_of_ideal_lem_88 {k : Type*} [CommRing k] {S : Type*}
    [CommRing S] [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n := by
  intro n
  induction n with
  | zero =>
      intro x _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        simp only [Derivation.leibniz, smul_eq_mul]
        refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
        have hb' : D a * b ∈ J ^ n * J := Ideal.mul_mem_mul (ih a ha) hb
        rw [← pow_succ] at hb'
        rw [mul_comm b (D a)]
        exact hb'
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb

theorem schemes_curves_le_of_ideal_lem_14 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : idealIdealDef_28 k (J ^ (n + 1)) ≤ J ^ n := by
  rw [schemes_curves_mem_of_ideal_lem_114]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm y _
      exact Ideal.mul_mem_right _ _ hm
    · intro a b ha hb
      exact Submodule.add_mem _ ha hb
  · intro D x hx
    exact schemes_curves_mem_of_ideal_lem_88 J D n x hx

private theorem schemes_curves_le_of_ideal_lem_84 {S : Type*} [CommRing S] (J : Ideal S) (m : ℕ) :
    J ^ (m + 1) ≤ J ^ m := by
  rw [pow_succ]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

theorem schemes_curves_le_of_ideal_lem_6 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : idealIdealDef_28 k (J ^ n) ≤ J ^ (n - 1) := by
  obtain _ | m := n
  · have h : (J ^ (0 - 1 : ℕ) : Ideal S) = ⊤ := by simp
    exact le_top.trans h.ge
  · have key : idealIdealDef_28 k (J ^ (m + 1)) ≤ J ^ m := by
      rw [schemes_curves_mem_of_ideal_lem_114]
      exact ⟨schemes_curves_le_of_ideal_lem_84 J m,
        fun D x hx => schemes_curves_mem_of_ideal_lem_88 J D m x hx⟩
    exact key

theorem schemes_curves_le_of_ideal_lem_116 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I P : Ideal S} {n : ℕ} (h : I ≤ P ^ n) : idealIdealDef_28 k I ≤ P ^ (n - 1) := by
  cases n with
  | zero =>
      have hP : P ^ (0 - 1) = (⊤ : Ideal S) := by
        rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
      exact le_of_le_of_eq le_top hP.symm
  | succ m =>
      have h2 : idealIdealDef_28 k I ≤ P ^ m :=
        (ideal_mono_prop_lem k h).trans (schemes_curves_le_of_ideal_lem_14 k P m)
      have hm : m + 1 - 1 = m := by omega
      exact le_of_le_of_eq h2 (congrArg (fun i => P ^ i) hm.symm)

theorem schemes_curves_mem_of_ideal_lem_64 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (f : KaehlerDifferential k S →ₗ[S] S) {x : S} (hx : x ∈ J) :
    f (KaehlerDifferential.D k S x) ∈ idealIdealDef_28 k J := by
  have h := schemes_curves_mem_of_ideal_lem_52 k J (f.compDer (KaehlerDifferential.D k S)) hx
  exact h

theorem ideal_abs_exists_lem_20 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    idealIdealDef_28 k J =
      J ⊔ Ideal.span {x : S | ∃ f : KaehlerDifferential k S →ₗ[S] S, ∃ y ∈ J,
        f (KaehlerDifferential.D k S y) = x} := by
  refine le_antisymm ?_ ?_
  · rw [schemes_curves_mem_of_ideal_lem_114]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine Submodule.mem_sup_right (Ideal.subset_span ?_)
    exact ⟨D.liftKaehlerDifferential, x, hx, D.liftKaehlerDifferential_comp_D x⟩
  · refine sup_le (schemes_curves_le_of_ideal_lem_54 k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨f, y, hy, rfl⟩
    exact schemes_curves_mem_of_ideal_lem_52 k J (f.compDer (KaehlerDifferential.D k S)) hy

theorem schemes_curves_mem_of_ideal_lem_82 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    idealIdealDef_28 k J ≤ K ↔
      J ≤ K ∧ ∀ f : KaehlerDifferential k S →ₗ[S] S, ∀ x ∈ J,
        f (KaehlerDifferential.D k S x) ∈ K := by
  rw [schemes_curves_mem_of_ideal_lem_114]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f x hx => ?_⟩
    have h := h2 (f.compDer (KaehlerDifferential.D k S)) x hx
    simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun D x hx => ?_⟩
    have h := h2 D.liftKaehlerDifferential x hx
    rwa [Derivation.liftKaehlerDifferential_comp_D] at h

def idealAbsDef_12 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => idealIdealDef_28 k (idealAbsDef_12 k r J)

theorem schemes_curves_eq_of_ideal_lem_372 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : idealAbsDef_12 k 0 J = J := rfl

theorem schemes_curves_eq_of_ideal_lem_148 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) :
    idealAbsDef_12 k (r + 1) J = idealIdealDef_28 k (idealAbsDef_12 k r J) := rfl

theorem schemes_curves_eq_of_ideal_lem_462 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : idealAbsDef_12 k 1 J = idealIdealDef_28 k J := rfl

theorem schemes_curves_eq_of_ideal_lem_14 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r s : ℕ) (J : Ideal S) :
    idealAbsDef_12 k (r + s) J = idealAbsDef_12 k r (idealAbsDef_12 k s J) := by
  induction r with
  | zero => rw [Nat.zero_add, schemes_curves_eq_of_ideal_lem_372]
  | succ r ih => rw [Nat.succ_add, schemes_curves_eq_of_ideal_lem_148, schemes_curves_eq_of_ideal_lem_148, ih]

theorem schemes_curves_le_of_ideal_lem_64 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : J ≤ idealAbsDef_12 k r J := by
  induction r with
  | zero => exact (schemes_curves_eq_of_ideal_lem_372 k J).ge
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_lem_148]
      exact ih.trans (schemes_curves_le_of_ideal_lem_54 k _)

theorem ideal_mono_prop_lem_2 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) : Monotone (idealAbsDef_12 k r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [schemes_curves_eq_of_ideal_lem_372, schemes_curves_eq_of_ideal_lem_372]
      exact h
  | succ r ih =>
      intro I J h
      rw [schemes_curves_eq_of_ideal_lem_148, schemes_curves_eq_of_ideal_lem_148]
      exact ideal_mono_prop_lem k (ih h)

theorem schemes_curves_le_of_ideal_lem_150 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : idealAbsDef_12 k r J ≤ idealAbsDef_12 k (r + 1) J := by
  rw [schemes_curves_eq_of_ideal_lem_148]
  exact schemes_curves_le_of_ideal_lem_54 k _

theorem schemes_curves_le_of_ideal_lem_128 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    idealAbsDef_12 k r J ≤ idealAbsDef_12 k r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, schemes_curves_eq_of_ideal_lem_14]
  exact schemes_curves_le_of_ideal_lem_64 k d _

theorem schemes_curves_le_of_ideal_lem_86 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r n : ℕ) (J : Ideal S) : idealAbsDef_12 k r (J ^ n) ≤ J ^ (n - r) := by
  induction r with
  | zero =>
      refine le_of_eq ?_
      rw [Nat.sub_zero, schemes_curves_eq_of_ideal_lem_372]
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_lem_148]
      have h1 : idealIdealDef_28 k (idealAbsDef_12 k r (J ^ n)) ≤ idealIdealDef_28 k (J ^ (n - r)) :=
        ideal_mono_prop_lem k ih
      have h2 : idealIdealDef_28 k (J ^ (n - r)) ≤ J ^ (n - r - 1) := schemes_curves_le_of_ideal_lem_6 k J (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [← h3]
      exact h1.trans h2

theorem schemes_curves_le_of_ideal_lem_34 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {I P : Ideal S} {n : ℕ} (r : ℕ) (h : I ≤ P ^ n) :
    idealAbsDef_12 k r I ≤ P ^ (n - r) := by
  induction r with
  | zero =>
      rw [schemes_curves_eq_of_ideal_lem_372, Nat.sub_zero]
      exact h
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_lem_148]
      have h1 : idealIdealDef_28 k (idealAbsDef_12 k r I) ≤ idealIdealDef_28 k (P ^ (n - r)) :=
        ideal_mono_prop_lem k ih
      have h2 : idealIdealDef_28 k (P ^ (n - r)) ≤ P ^ (n - r - 1) := schemes_curves_le_of_ideal_lem_6 k P (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [h3] at h2
      exact h1.trans h2

private theorem schemes_curves_le_of_ideal_lem_2 {S : Type*} [CommRing S] (g : ℕ → Ideal S)
    (n i : ℕ) (hi : i ≤ n) : g i ≤ ⨆ j ≤ n, g j :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem schemes_curves_le_of_ideal_lem_110 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (I J : Ideal S) :
    idealAbsDef_12 k r (I * J) ≤
      ⨆ i ≤ r, idealAbsDef_12 k i I * idealAbsDef_12 k (r - i) J := by
  induction r with
  | zero =>
      have h0 : idealAbsDef_12 k 0 (I * J)
          = idealAbsDef_12 k 0 I * idealAbsDef_12 k (0 - 0) J := rfl
      rw [h0]
      exact schemes_curves_le_of_ideal_lem_2
        (fun j => idealAbsDef_12 k j I * idealAbsDef_12 k (0 - j) J) 0 0 le_rfl
  | succ r ih =>
      have core_arithmetic_exists_lem_630 : ∀ i : ℕ, i ≤ r →
          idealIdealDef_28 k (idealAbsDef_12 k i I * idealAbsDef_12 k (r - i) J) ≤
            ⨆ j ≤ r + 1, idealAbsDef_12 k j I * idealAbsDef_12 k (r + 1 - j) J := by
        intro i hi
        refine le_trans (schemes_curves_le_of_ideal_lem_148 k _ _) (sup_le ?_ ?_)
        · have h1 : r + 1 - i = r - i + 1 := by omega
          have h2 : idealAbsDef_12 k i I * idealIdealDef_28      k (idealAbsDef_12 k (r - i) J)
              = idealAbsDef_12 k i I * idealAbsDef_12          k (r + 1 - i) J := by
            rw [h1, schemes_curves_eq_of_ideal_lem_148]
          rw [h2]
          exact schemes_curves_le_of_ideal_lem_2
            (fun j => idealAbsDef_12 k j I * idealAbsDef_12    k (r + 1 - j) J) (r + 1) i (by omega)
        · have h3 : r + 1 - (i + 1) = r - i := by omega
          have h4 : idealAbsDef_12 k (r - i) J * idealIdealDef_28  k (idealAbsDef_12 k i I)
              = idealAbsDef_12 k (i + 1) I * idealAbsDef_12      k (r + 1 - (i + 1)) J := by
            rw [h3, schemes_curves_eq_of_ideal_lem_148, mul_comm]
          rw [h4]
          exact schemes_curves_le_of_ideal_lem_2
            (fun j => idealAbsDef_12 k j I * idealAbsDef_12      k (r + 1 - j) J) (r + 1) (i + 1)
            (by omega)
      have h_eq_hyp_1326 : idealIdealDef_28 k (idealAbsDef_12 k r (I * J)) ≤
          ⨆ j ≤ r + 1, idealAbsDef_12 k j I * idealAbsDef_12 k (r + 1 - j) J := by
        refine le_trans (ideal_mono_prop_lem k ih) ?_
        refine le_trans (schemes_curves_le_of_ideal_lem_124 k _) ?_
        refine iSup_le fun i => ?_
        refine le_trans (schemes_curves_le_of_ideal_lem_124 k _) ?_
        exact iSup_le fun hi => core_arithmetic_exists_lem_630 i hi
      rw [schemes_curves_eq_of_ideal_lem_148]
      exact h_eq_hyp_1326

end SchemesCurvesNs936
