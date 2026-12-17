import Mathlib

namespace AuxNs6572

theorem mem_of_derivation_ideal_lem_21 {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (D : Derivation k S S) {G : Set S} {T : Ideal S} (h_step_13020 : Ideal.span G ≤ T)
    (hD : ∀ g ∈ G, D g ∈ T) {x : S} (hx : x ∈ Ideal.span G) : D x ∈ T := by
  induction hx using Submodule.span_induction with
  | mem g hg => exact hD g hg
  | zero => simp
  | add a b _ _ iha ihb => simpa using Submodule.add_mem T iha ihb
  | smul a b hb ihb =>
      have hb' : b ∈ T := h_step_13020 hb
      have hD' : D (a • b) = a • D b + b • D a := by
        rw [smul_eq_mul, D.leibniz]
      rw [hD', smul_eq_mul, smul_eq_mul]
      exact Submodule.add_mem T (Ideal.mul_mem_left T a ihb) (Ideal.mul_mem_right (D a) T hb')

def idealDef_67 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x}

private theorem derivation_ideal_eq_lem_3 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    idealDef_67 k J = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl

theorem le_of_ideal_lem_43 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : J ≤ idealDef_67 k J := by
  rw [derivation_ideal_eq_lem_3]
  exact le_sup_left

theorem mem_of_derivation_ideal_lem_9 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) {x : S} (hx : x ∈ J) :
    D x ∈ idealDef_67 k J := by
  rw [derivation_ideal_eq_lem_3]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, x, hx, rfl⟩)

theorem derivation_iff_of_ideal_lem (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    idealDef_67 k J ≤ K ↔ J ≤ K ∧ ∀ D : Derivation k S S, ∀ x ∈ J, D x ∈ K := by
  rw [derivation_ideal_eq_lem_3, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D x hx => h2 ⟨D, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, y, hy, rfl⟩
    exact h2 D y hy

theorem aux_mono_lem_67 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    Monotone (idealDef_67 k : Ideal S → Ideal S) := by
  intro I J h
  rw [derivation_iff_of_ideal_lem]
  exact ⟨h.trans (le_of_ideal_lem_43 k J), fun D x hx => mem_of_derivation_ideal_lem_9 k J D (h hx)⟩

theorem le_of_ideal_lem_40 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I J : Ideal S} (h : I ≤ J) : idealDef_67 k I ≤ idealDef_67 k J :=
  aux_mono_lem_67 k h

theorem ideal_eq_lem_53 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    idealDef_67 k (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (le_of_ideal_lem_43 k ⊤)

theorem ideal_eq_lem_70 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    idealDef_67 k (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [derivation_iff_of_ideal_lem]
  refine ⟨le_rfl, fun D x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem eq_of_ideal_lem_51 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) : idealDef_67 k (I ⊔ J) = idealDef_67 k I ⊔ idealDef_67 k J := by
  refine le_antisymm ?_ (sup_le (aux_mono_lem_67 k le_sup_left) (aux_mono_lem_67 k le_sup_right))
  rw [derivation_iff_of_ideal_lem]
  refine ⟨sup_le_sup (le_of_ideal_lem_43 k I) (le_of_ideal_lem_43 k J), ?_⟩
  intro D x hx
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  simp only [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (mem_of_derivation_ideal_lem_9 k I D hy))
    (Submodule.mem_sup_right (mem_of_derivation_ideal_lem_9 k J D hz))

theorem i_sup_le_of_ideal_lem_7 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {ι : Sort*} (J : ι → Ideal S) :
    idealDef_67 k (⨆ i, J i) ≤ ⨆ i, idealDef_67 k (J i) := by
  have h_step_26873 : (⨆ i, J i) = Ideal.span (⋃ i, (J i : Set S)) := Submodule.iSup_eq_span J
  have hle : (⨆ i, J i) ≤ ⨆ i, idealDef_67 k (J i) :=
    iSup_le fun i => (le_of_ideal_lem_43 k (J i)).trans (le_iSup (fun j => idealDef_67 k (J j)) i)
  rw [derivation_iff_of_ideal_lem]
  refine ⟨hle, ?_⟩
  intro D x hx
  rw [h_step_26873] at hx
  refine mem_of_derivation_ideal_lem_21 D ?_ ?_ hx
  · rw [← h_step_26873]
    exact hle
  · intro g hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    have hi' : g ∈ J i := hi
    exact le_iSup (fun j => idealDef_67 k (J j)) i
      (mem_of_derivation_ideal_lem_9 k (J i) D hi')

theorem derivation_ideal_eq_lem (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (G : Set S) :
    idealDef_67 k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ g ∈ G, D g = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivation_iff_of_ideal_lem]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine mem_of_derivation_ideal_lem_21 D le_sup_left ?_ hx
    intro g hg
    exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, g, hg, rfl⟩)
  · refine sup_le (le_of_ideal_lem_43 k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, g, hg, rfl⟩
    exact mem_of_derivation_ideal_lem_9 k _ D (Ideal.subset_span hg)

private theorem mem_of_derivation_submodule_lem {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_step_25241 : Set (Derivation k S S)) (J K : Ideal S)
    (h : ∀ D ∈ h_step_25241, ∀ x ∈ J, D x ∈ K) {D : Derivation k S S}
    (h_step_54662 : D ∈ Submodule.span S h_step_25241) : ∀ x ∈ J, D x ∈ K := by
  induction h_step_54662 using Submodule.span_induction with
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

theorem ideal_eq_of_derivation_submodule_lem_2 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_step_25241 : Set (Derivation k S S))
    (hD : Submodule.span S h_step_25241 = ⊤) (J : Ideal S) :
    idealDef_67 k J = J ⊔ Ideal.span {x : S | ∃ D ∈ h_step_25241, ∃ y ∈ J, D y = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivation_iff_of_ideal_lem]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine mem_of_derivation_submodule_lem h_step_25241 J _ ?_ ?_ x hx
    · intro D' hD' y hy
      exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', y, hy, rfl⟩)
    · rw [hD]
      exact Submodule.mem_top
  · refine sup_le (le_of_ideal_lem_43 k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, y, hy, rfl⟩
    exact mem_of_derivation_ideal_lem_9 k J D hy

theorem ideal_eq_of_derivation_submodule_lem (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_step_25241 : Set (Derivation k S S))
    (hD : Submodule.span S h_step_25241 = ⊤) (G : Set S) :
    idealDef_67 k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ h_step_25241, ∃ g ∈ G, D g = x} := by
  have key : ∀ D : Derivation k S S, D ∈ Submodule.span S h_step_25241 →
      ∀ y ∈ Ideal.span G,
        D y ∈ (Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ h_step_25241, ∃ g ∈ G, D g = x} : Ideal S) := by
    intro D h_step_54662
    induction h_step_54662 using Submodule.span_induction with
    | mem D' hD' =>
        intro y hy
        refine mem_of_derivation_ideal_lem_21 D' le_sup_left ?_ hy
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
  · rw [derivation_iff_of_ideal_lem]
    refine ⟨le_sup_left, fun D y hy => ?_⟩
    refine key D ?_ y hy
    rw [hD]
    exact Submodule.mem_top
  · refine sup_le (le_of_ideal_lem_43 k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, g, hg, rfl⟩
    exact mem_of_derivation_ideal_lem_9 k _ D (Ideal.subset_span hg)

theorem le_of_ideal_lem_91 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) :
    idealDef_67 k (I * J) ≤ I * idealDef_67 k J ⊔ J * idealDef_67 k I := by
  rw [derivation_iff_of_ideal_lem]
  constructor
  · rw [Ideal.mul_le]
    intro r hr s hs
    exact Submodule.mem_sup_left (Ideal.mul_mem_mul hr (le_of_ideal_lem_43 k J hs))
  · intro D x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm n hn
      simp only [Derivation.leibniz, smul_eq_mul]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_sup_left
          (Ideal.mul_mem_mul hm (mem_of_derivation_ideal_lem_9 k J D hn))
      · exact Submodule.mem_sup_right
          (Ideal.mul_mem_mul hn (mem_of_derivation_ideal_lem_9 k I D hm))
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

private theorem mem_of_derivation_ideal_lem_3 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n * idealDef_67 k J := by
  intro n
  induction n with
  | zero =>
      intro x hx
      have hx' : x ∈ J := by simpa using hx
      have h := mem_of_derivation_ideal_lem_9 k J D hx'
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
        · exact Ideal.mul_mem_mul ha (mem_of_derivation_ideal_lem_9 k J D hb)
        · have h2 : b * D a ∈ J * (J ^ n * idealDef_67 k J) :=
            Ideal.mul_mem_mul hb (ih a ha)
          have h3 : J * (J ^ n * idealDef_67 k J) = J ^ (n + 1) * idealDef_67 k J := by
            rw [← mul_assoc, pow_succ, mul_comm J (J ^ n)]
          rwa [h3] at h2
      · intro y z hy hz
        simpa using Submodule.add_mem _ hy hz

theorem le_of_ideal_lem_70 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : idealDef_67 k (J ^ (n + 1)) ≤ J ^ n * idealDef_67 k J := by
  rw [derivation_iff_of_ideal_lem]
  refine ⟨?_, ?_⟩
  · rw [pow_succ]
    exact Ideal.mul_le.mpr fun a ha b hb => Ideal.mul_mem_mul ha (le_of_ideal_lem_43 k J hb)
  · intro D x hx
    exact mem_of_derivation_ideal_lem_3 k J D n x hx

private theorem mem_of_derivation_ideal_lem_15 {k : Type*} [CommRing k] {S : Type*}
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

theorem le_of_ideal_lem_17 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : idealDef_67 k (J ^ (n + 1)) ≤ J ^ n := by
  rw [derivation_iff_of_ideal_lem]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm y _
      exact Ideal.mul_mem_right _ _ hm
    · intro a b ha hb
      exact Submodule.add_mem _ ha hb
  · intro D x hx
    exact mem_of_derivation_ideal_lem_15 J D n x hx

private theorem le_of_ideal_lem_59 {S : Type*} [CommRing S] (J : Ideal S) (m : ℕ) :
    J ^ (m + 1) ≤ J ^ m := by
  rw [pow_succ]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

theorem le_of_ideal_lem_9 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : idealDef_67 k (J ^ n) ≤ J ^ (n - 1) := by
  obtain _ | m := n
  · have h : (J ^ (0 - 1 : ℕ) : Ideal S) = ⊤ := by simp
    exact le_top.trans h.ge
  · have key : idealDef_67 k (J ^ (m + 1)) ≤ J ^ m := by
      rw [derivation_iff_of_ideal_lem]
      exact ⟨le_of_ideal_lem_59 J m,
        fun D x hx => mem_of_derivation_ideal_lem_15 J D m x hx⟩
    exact key

theorem le_of_ideal_lem_78 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I P : Ideal S} {n : ℕ} (h : I ≤ P ^ n) : idealDef_67 k I ≤ P ^ (n - 1) := by
  cases n with
  | zero =>
      have hP : P ^ (0 - 1) = (⊤ : Ideal S) := by
        rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
      exact le_of_le_of_eq le_top hP.symm
  | succ m =>
      have h2 : idealDef_67 k I ≤ P ^ m :=
        (aux_mono_lem_67 k h).trans (le_of_ideal_lem_17 k P m)
      have hm : m + 1 - 1 = m := by omega
      exact le_of_le_of_eq h2 (congrArg (fun i => P ^ i) hm.symm)

theorem kaehler_mem_of_linear_map_ideal_lem (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (f : KaehlerDifferential k S →ₗ[S] S) {x : S} (hx : x ∈ J) :
    f (KaehlerDifferential.D k S x) ∈ idealDef_67 k J := by
  have h := mem_of_derivation_ideal_lem_9 k J (f.compDer (KaehlerDifferential.D k S)) hx
  exact h

theorem kaehler_linear_map_eq_lem (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    idealDef_67 k J =
      J ⊔ Ideal.span {x : S | ∃ f : KaehlerDifferential k S →ₗ[S] S, ∃ y ∈ J,
        f (KaehlerDifferential.D k S y) = x} := by
  refine le_antisymm ?_ ?_
  · rw [derivation_iff_of_ideal_lem]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine Submodule.mem_sup_right (Ideal.subset_span ?_)
    exact ⟨D.liftKaehlerDifferential, x, hx, D.liftKaehlerDifferential_comp_D x⟩
  · refine sup_le (le_of_ideal_lem_43 k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨f, y, hy, rfl⟩
    exact mem_of_derivation_ideal_lem_9 k J (f.compDer (KaehlerDifferential.D k S)) hy

theorem kaehler_linear_map_iff_of_ideal_lem (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    idealDef_67 k J ≤ K ↔
      J ≤ K ∧ ∀ f : KaehlerDifferential k S →ₗ[S] S, ∀ x ∈ J,
        f (KaehlerDifferential.D k S x) ∈ K := by
  rw [derivation_iff_of_ideal_lem]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f x hx => ?_⟩
    have h := h2 (f.compDer (KaehlerDifferential.D k S)) x hx
    simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun D x hx => ?_⟩
    have h := h2 D.liftKaehlerDifferential x hx
    rwa [Derivation.liftKaehlerDifferential_comp_D] at h

def idealDef_43 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => idealDef_67 k (idealDef_43 k r J)

theorem eq_of_ideal_lem_76 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : idealDef_43 k 0 J = J := rfl

theorem eq_of_ideal_lem_29 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) :
    idealDef_43 k (r + 1) J = idealDef_67 k (idealDef_43 k r J) := rfl

theorem eq_of_ideal_lem_96 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : idealDef_43 k 1 J = idealDef_67 k J := rfl

theorem eq_of_ideal_lem_3 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r s : ℕ) (J : Ideal S) :
    idealDef_43 k (r + s) J = idealDef_43 k r (idealDef_43 k s J) := by
  induction r with
  | zero => rw [Nat.zero_add, eq_of_ideal_lem_76]
  | succ r ih => rw [Nat.succ_add, eq_of_ideal_lem_29, eq_of_ideal_lem_29, ih]

theorem le_of_ideal_lem_46 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : J ≤ idealDef_43 k r J := by
  induction r with
  | zero => exact (eq_of_ideal_lem_76 k J).ge
  | succ r ih =>
      rw [eq_of_ideal_lem_29]
      exact ih.trans (le_of_ideal_lem_43 k _)

theorem ideal_mono_lem_2 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) : Monotone (idealDef_43 k r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [eq_of_ideal_lem_76, eq_of_ideal_lem_76]
      exact h
  | succ r ih =>
      intro I J h
      rw [eq_of_ideal_lem_29, eq_of_ideal_lem_29]
      exact aux_mono_lem_67 k (ih h)

theorem le_of_ideal_lem_92 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : idealDef_43 k r J ≤ idealDef_43 k (r + 1) J := by
  rw [eq_of_ideal_lem_29]
  exact le_of_ideal_lem_43 k _

theorem le_of_ideal_lem_86 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    idealDef_43 k r J ≤ idealDef_43 k r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, eq_of_ideal_lem_3]
  exact le_of_ideal_lem_46 k d _

theorem le_of_ideal_lem_61 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r n : ℕ) (J : Ideal S) : idealDef_43 k r (J ^ n) ≤ J ^ (n - r) := by
  induction r with
  | zero =>
      refine le_of_eq ?_
      rw [Nat.sub_zero, eq_of_ideal_lem_76]
  | succ r ih =>
      rw [eq_of_ideal_lem_29]
      have h1 : idealDef_67 k (idealDef_43 k r (J ^ n)) ≤ idealDef_67 k (J ^ (n - r)) :=
        aux_mono_lem_67 k ih
      have h2 : idealDef_67 k (J ^ (n - r)) ≤ J ^ (n - r - 1) := le_of_ideal_lem_9 k J (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [← h3]
      exact h1.trans h2

theorem le_of_ideal_lem_29 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {I P : Ideal S} {n : ℕ} (r : ℕ) (h : I ≤ P ^ n) :
    idealDef_43 k r I ≤ P ^ (n - r) := by
  induction r with
  | zero =>
      rw [eq_of_ideal_lem_76, Nat.sub_zero]
      exact h
  | succ r ih =>
      rw [eq_of_ideal_lem_29]
      have h1 : idealDef_67 k (idealDef_43 k r I) ≤ idealDef_67 k (P ^ (n - r)) :=
        aux_mono_lem_67 k ih
      have h2 : idealDef_67 k (P ^ (n - r)) ≤ P ^ (n - r - 1) := le_of_ideal_lem_9 k P (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [h3] at h2
      exact h1.trans h2

private theorem i_sup_le_of_ideal_lem {S : Type*} [CommRing S] (g : ℕ → Ideal S)
    (n i : ℕ) (hi : i ≤ n) : g i ≤ ⨆ j ≤ n, g j :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem i_sup_le_of_ideal_lem_6 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (I J : Ideal S) :
    idealDef_43 k r (I * J) ≤
      ⨆ i ≤ r, idealDef_43 k i I * idealDef_43 k (r - i) J := by
  induction r with
  | zero =>
      have h0 : idealDef_43 k 0 (I * J)
          = idealDef_43 k 0 I * idealDef_43 k (0 - 0) J := rfl
      rw [h0]
      exact i_sup_le_of_ideal_lem
        (fun j => idealDef_43 k j I * idealDef_43 k (0 - j) J) 0 0 le_rfl
  | succ r ih =>
      have aux_sym_5024 : ∀ i : ℕ, i ≤ r →
          idealDef_67 k (idealDef_43 k i I * idealDef_43 k (r - i) J) ≤
            ⨆ j ≤ r + 1, idealDef_43 k j I * idealDef_43 k (r + 1 - j) J := by
        intro i hi
        refine le_trans (le_of_ideal_lem_91 k _ _) (sup_le ?_ ?_)
        · have h1 : r + 1 - i = r - i + 1 := by omega
          have h2 : idealDef_43 k i I * idealDef_67      k (idealDef_43 k (r - i) J)
              = idealDef_43 k i I * idealDef_43          k (r + 1 - i) J := by
            rw [h1, eq_of_ideal_lem_29]
          rw [h2]
          exact i_sup_le_of_ideal_lem
            (fun j => idealDef_43 k j I * idealDef_43    k (r + 1 - j) J) (r + 1) i (by omega)
        · have h3 : r + 1 - (i + 1) = r - i := by omega
          have h4 : idealDef_43 k (r - i) J * idealDef_67  k (idealDef_43 k i I)
              = idealDef_43 k (i + 1) I * idealDef_43      k (r + 1 - (i + 1)) J := by
            rw [h3, eq_of_ideal_lem_29, mul_comm]
          rw [h4]
          exact i_sup_le_of_ideal_lem
            (fun j => idealDef_43 k j I * idealDef_43      k (r + 1 - j) J) (r + 1) (i + 1)
            (by omega)
      have h_step_7688 : idealDef_67 k (idealDef_43 k r (I * J)) ≤
          ⨆ j ≤ r + 1, idealDef_43 k j I * idealDef_43 k (r + 1 - j) J := by
        refine le_trans (aux_mono_lem_67 k ih) ?_
        refine le_trans (i_sup_le_of_ideal_lem_7 k _) ?_
        refine iSup_le fun i => ?_
        refine le_trans (i_sup_le_of_ideal_lem_7 k _) ?_
        exact iSup_le fun hi => aux_sym_5024 i hi
      rw [eq_of_ideal_lem_29]
      exact h_step_7688

end AuxNs6572
