module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Proofs.Derivation.DerivationMatrixDet38
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyMem2
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEqZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial aux_sym_4157

namespace AuxNs4535

theorem eq_zero_of_number_field_lem_9 (P : Pair) (hg : ∀ j, P.g j = 1 ∧ P.deg j = 0) {F : Type} [Field F] [NumberField F]
    (z : Fin (P.M + 1) → F) : P.logSumDef_13 z = 0 := by
  obtain ⟨j₀, -⟩ := P.proper
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      ¬ ∀ j, ∃ b, v.valuation F (aeval z (P.g j)) < v.valuation F (z b) ^ P.deg j := by
    intro v aux_sym_6589
    obtain ⟨b, hb⟩ := aux_sym_6589 j₀
    rw [(hg j₀).1, (hg j₀).2] at hb
    simp at hb
  simp [Pair.logSumDef_13, h]

theorem of_number_field_alg_hom_lem_5 (h_step_47016 : auxDef_8874) (P : Pair) (hn : 0 < P.n) (hg : ∀ j, P.g j = 1 ∧ P.deg j = 0)
    (f : Fin (P.n + 1) → P.K) (hf : ∀ i, P.prodDef_20 1 0 (f i))
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0)
    (hspec : ∃ (F' : Type) (_ : Field F') (_ : NumberField F'),
      ∀ A : Subalgebra ℚ P.K, A.FG → Nonempty (A →ₐ[ℚ] F')) : False := by
  obtain ⟨F', _, _, hF'⟩ := hspec
  obtain ⟨U, hU⟩ := h_step_47016 P 1 f hn hf hind F' 0
  obtain ⟨φ⟩ := hF' U.A U.fg
  have h := hU φ
  rw [eq_zero_of_number_field_lem_9 P hg] at h
  exact lt_irrefl _ h

variable {C : Type} [Field C] [CharZero C] {r N : ℕ}

def auxDef_212 (y : Fin (r + 1) → C) (γ : Fin N → C) : IntermediateField ℚ C :=
  IntermediateField.adjoin ℚ (Set.range (Sum.elim y γ))

theorem aux_mem_lem_429 (y : Fin (r + 1) → C) (γ : Fin N → C) (l : Fin (r + 1)) :
    y l ∈ auxDef_212 y γ :=
  IntermediateField.subset_adjoin _ _ ⟨Sum.inl l, rfl⟩

theorem aux_mem_lem_2739 (y : Fin (r + 1) → C) (γ : Fin N → C) (j : Fin N) :
    γ j ∈ auxDef_212 y γ :=
  IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩

open Classical in
def aux_sym_271 (y : Fin (r + 1) → C) (γ : Fin N → C) (aux_sym_6436 : Fin (N + 1) × Fin (r + 1)) : C :=
  (Fin.cons 1 γ : Fin (N + 1) → C) aux_sym_6436.1 * if y aux_sym_6436.2 = 0 then 1 else y aux_sym_6436.2

theorem aux_sym_4821 (y : Fin (r + 1) → C) (γ : Fin N → C) (aux_sym_6436 : Fin (N + 1) × Fin (r + 1)) :
    aux_sym_271 y γ aux_sym_6436 ∈ auxDef_212 y γ := by
  refine mul_mem ?_ ?_
  · refine Fin.cases ?_ (fun j => ?_) aux_sym_6436.1
    · simpa using one_mem _
    · simpa using aux_mem_lem_2739 y γ j
  · split_ifs
    · exact one_mem _
    · exact aux_mem_lem_429 y γ _

theorem aux_sym_9665 {y : Fin (r + 1) → C} {γ : Fin N → C} (hγ : ∀ j, γ j ≠ 0) (aux_sym_6436 : Fin (N + 1) × Fin (r + 1)) :
    aux_sym_271 y γ aux_sym_6436 ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · refine Fin.cases ?_ (fun j => ?_) aux_sym_6436.1
    · simp
    · simpa using hγ j
  · split_ifs with h
    · exact one_ne_zero
    · exact h

def aux_sym_329 (o : Fin (r + 1)) : Fin (N * (r + 1) + r + 1) ≃ Fin (N + 1) × Fin (r + 1) :=
  let e : Fin (N * (r + 1) + r + 1) ≃ Fin (N + 1) × Fin (r + 1) :=
    (finCongr (by ring)).trans finProdFinEquiv.symm
  e.trans (Equiv.swap (e 0) (0, o))

theorem aux_eq_lem_16582 (o : Fin (r + 1)) : aux_sym_329 (N := N) o 0 = (0, o) := by
  simp [aux_sym_329]

theorem aux_lem_21477 {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    aux_sym_271 y γ (0, o) = 1 := by
  simp [aux_sym_271, hyo]

theorem aux_eq_lem_16309 {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    IntermediateField.adjoin ℚ (Set.range fun i => aux_sym_271 y γ (aux_sym_329 o i)) = auxDef_212 y γ := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact aux_sym_4821 y γ _
  · rintro _ ⟨l | j, rfl⟩
    · by_cases hl : y l = 0
      · simp [hl]
      · refine IntermediateField.subset_adjoin _ _ ⟨(aux_sym_329 o).symm (0, l), ?_⟩
        simp [aux_sym_271, hl]
    · refine IntermediateField.subset_adjoin _ _ ⟨(aux_sym_329 o).symm (j.succ, o), ?_⟩
      simp [aux_sym_271, hyo]

theorem intermediate_field_eq_lem_25 {y : Fin (r + 1) → C} (γ : Fin N → C) {o : Fin (r + 1)} (hyo : y o = 1) :
    IntermediateField.adjoin ℚ (Set.range fun i =>
      (⟨aux_sym_271 y γ (aux_sym_329 o i), aux_sym_4821 y γ _⟩ : auxDef_212 y γ)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range fun i =>
      (⟨aux_sym_271 y γ (aux_sym_329 o i), aux_sym_4821 y γ _⟩ : auxDef_212 y γ))).map (auxDef_212 y γ).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (aux_eq_lem_16309 γ hyo).symm ▸ z.2
  obtain ⟨z', hz', h_step_45611⟩ := hz
  exact (Subtype.ext h_step_45611 : z' = z) ▸ hz'

def aux_sym_352 (y : Fin (r + 1) → C) (γ : Fin N → C) (o : Fin (r + 1)) (hyo : y o = 1) (hγ : ∀ j, γ j ≠ 0) {n : ℕ}
    (aux_sym_1508 : Basis (Fin n) (auxDef_212 y γ) (Derivation ℚ (auxDef_212 y γ) (auxDef_212 y γ))) : Pair where
  K := auxDef_212 y γ
  M := N * (r + 1) + r
  x i := ⟨aux_sym_271 y γ (aux_sym_329 o i), aux_sym_4821 y γ _⟩
  x_zero := Subtype.ext (by simp [aux_eq_lem_16582, aux_lem_21477 γ hyo])
  x_ne i h := aux_sym_9665 hγ _ (congrArg Subtype.val h)
  intermediate_field_fld_3 := intermediate_field_eq_lem_25 γ hyo
  n := n
  aux_sym_1508 := aux_sym_1508
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def aux_sym_9361 (y : Fin (r + 1) → C) (γ : Fin N → C) (o : Fin (r + 1)) (b : Fin (N * (r + 1) + r + 1)) :
    Subalgebra ℚ C :=
  Algebra.adjoin ℚ (Set.range fun i => aux_sym_271 y γ (aux_sym_329 o i) / aux_sym_271 y γ (aux_sym_329 o b))

theorem iff_of_derivation_lem_5 {y : Fin (r + 1) → C} {γ : Fin N → C} {o : Fin (r + 1)} (hyo : y o = 1)
    (hγ : ∀ j, γ j ≠ 0) {n : ℕ}
    (aux_sym_1508 : Basis (Fin n) (auxDef_212 y γ) (Derivation ℚ (auxDef_212 y γ) (auxDef_212 y γ)))
    (b : Fin (N * (r + 1) + r + 1)) (z : auxDef_212 y γ) :
    z ∈ (aux_sym_352 y γ o hyo hγ aux_sym_1508).aux_sym_7565 b ↔ (z : C) ∈ aux_sym_9361 y γ o b := by
  have aux_sym_5060 : (Algebra.adjoin ℚ (Set.range fun i => (aux_sym_352 y γ o hyo hγ aux_sym_1508).x i / (aux_sym_352 y γ o hyo hγ aux_sym_1508).x b)).map
      (auxDef_212 y γ).val = aux_sym_9361 y γ o b := by
    refine (AlgHom.map_adjoin _ _).trans (congrArg _ (Set.ext fun w => ⟨?_, ?_⟩))
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  constructor
  · intro hz
    rw [← aux_sym_5060]
    exact ⟨z, hz, rfl⟩
  · intro hz
    rw [← aux_sym_5060] at hz
    obtain ⟨z', hz', h_step_45611⟩ := hz
    exact (Subtype.ext h_step_45611 : z' = z) ▸ hz'

theorem aux_mem_lem_1153 {t : C} (ht : IsAlgebraic ℚ t) (h0 : t ≠ 0) : t ∈ Algebra.adjoin ℚ {t⁻¹} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht.inv]
  simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℚ t⁻¹)

open Classical in
theorem aux_eq_zero_lem_114 (y : Fin (r + 1) → C) (γ : Fin N → C) (j j' : Fin (N + 1)) (l l' : Fin (r + 1)) :
    aux_sym_271 y γ (j, l) / aux_sym_271 y γ (j', l') =
      ((Fin.cons 1 γ : Fin (N + 1) → C) j / (Fin.cons 1 γ : Fin (N + 1) → C) j') *
        ((if y l = 0 then 1 else y l) / if y l' = 0 then 1 else y l') := by
  simp only [aux_sym_271]
  ring

theorem aux_ne_zero_lem_1034 {y : Fin (r + 1) → C} {γ : Fin N → C} {o : Fin (r + 1)} (hyo : y o = 1)
    (hγ : ∀ j, γ j ≠ 0) (h_step_40705 : ∀ j, IsAlgebraic ℚ (γ j)) (b : Fin (N * (r + 1) + r + 1)) :
    (∀ j, γ j ∈ aux_sym_9361 y γ o b) ∧ ∃ c, y c ≠ 0 ∧ ∀ l, y l / y c ∈ aux_sym_9361 y γ o b := by
  classical
  obtain ⟨⟨j', l'⟩, hb⟩ : ∃ p, aux_sym_329 (N := N) o b = p := ⟨_, rfl⟩
  have gen : ∀ aux_sym_6436, aux_sym_271 y γ aux_sym_6436 / aux_sym_271 y γ (j', l') ∈ aux_sym_9361 y γ o b := fun aux_sym_6436 =>
    Algebra.subset_adjoin ⟨(aux_sym_329 o).symm aux_sym_6436, by simp [hb]⟩
  set g : Fin (N + 1) → C := Fin.cons 1 γ with hg
  have hg0 : ∀ j, g j ≠ 0 := fun j => Fin.cases (by simp [hg]) (fun j => by simpa [hg] using hγ j) j
  have hga : ∀ j, IsAlgebraic ℚ (g j) := fun j => Fin.cases (by simpa [hg] using isAlgebraic_one)
    (fun j => by simpa [hg] using h_step_40705 j) j
  have hu0 : (if y l' = 0 then (1 : C) else y l') ≠ 0 := by split_ifs with h <;> simp [h]
  have hinv : (g j')⁻¹ ∈ aux_sym_9361 y γ o b := by
    have := gen (0, l')
    rw [aux_eq_zero_lem_114, div_self hu0, mul_one] at this
    simpa [hg] using this
  have hj' : g j' ∈ aux_sym_9361 y γ o b :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hinv) (aux_mem_lem_1153 (hga j') (hg0 j'))
  have h_step_9107 : ∀ j, g j ∈ aux_sym_9361 y γ o b := by
    intro j
    have h1 := gen (j, l')
    rw [aux_eq_zero_lem_114, div_self hu0, mul_one] at h1
    have := mul_mem h1 hj'
    rwa [div_mul_cancel₀ _ (hg0 j')] at this
  refine ⟨fun j => by simpa [hg] using h_step_9107 j.succ, ?_⟩
  by_cases hl' : y l' = 0
  · refine ⟨o, by simp [hyo], fun l => ?_⟩
    rw [hyo, div_one]
    by_cases hl : y l = 0
    · rw [hl]; exact zero_mem _
    · have := gen (j', l)
      rw [aux_eq_zero_lem_114, div_self (hg0 j'), one_mul] at this
      simpa [hl, hl'] using this
  · refine ⟨l', hl', fun l => ?_⟩
    by_cases hl : y l = 0
    · rw [hl, zero_div]; exact zero_mem _
    · have := gen (j', l)
      rw [aux_eq_zero_lem_114, div_self (hg0 j'), one_mul] at this
      simpa [hl, hl'] using this

theorem aux_sym_8037 {k : Type} [Field k] [Algebra k C] {σ : Type} (S : Subalgebra ℚ C)
    (hk : ∀ t : k, algebraMap k C t ∈ S) {v : σ → C} (aux_sym_6589 : ∀ l, v l ∈ S) (c : MvPolynomial σ k) : aeval v c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp => simpa using mul_mem hp (aux_sym_6589 l)

section Transfer
variable {E : Type} [Field E] [CharZero E] [Algebra E C]

theorem sum_eq_of_derivation_lem_32 {R A M ι : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem aux_lem_544 (K₀ : IntermediateField ℚ C) (hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e))
    (δ : Derivation ℚ K₀ K₀) : ∃ Δ : Derivation E C C, ∀ t : K₀, Δ (t : C) = (δ t : C) := by
  obtain ⟨h_step_54303, h₀⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := ℚ) (C := K₀) (K := C) δ
  obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := ℚ) (C := E) (K := C) h_step_54303
    fun e => IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 h_step_54303 (hE e)
  exact ⟨v, fun t => (aux_sym_6589 _).trans (h₀ t)⟩

theorem sum_eq_lem_664 (K₀ : IntermediateField ℚ C) {m : ℕ} {t : Fin m → K₀} (ht : IsTranscendenceBasis ℚ t)
    (b' : Basis (Fin m) K₀ (Derivation ℚ K₀ K₀)) (hb' : ∀ i j, b' i (t j) = if i = j then 1 else 0)
    (u : Derivation ℚ C C) (s : K₀) : u (s : C) = ∑ i, u (t i : C) * (b' i s : C) := by
  obtain ⟨b, hb⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (E := ℚ) (C := K₀) (K := C) ht
  have key : ∀ (D : Derivation ℚ K₀ C) (s : K₀), D s = ∑ i, D (t i) * b i s := by
    intro D s
    let ev : K₀ → (Derivation ℚ K₀ C →ₗ[C] C) := fun s =>
      { toFun := fun D => D s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrep : ∀ j, b.repr D j = D (t j) := by
      intro j
      have h := congrArg (ev (t j)) (b.sum_repr D)
      simp only [map_sum, map_smul, ev, LinearMap.coe_mk, AddHom.coe_mk, hb, smul_eq_mul] at h
      simpa using h
    have h := congrArg (ev s) (b.sum_repr D)
    simp only [map_sum, map_smul, ev, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at h
    rw [← h]
    simp [hrep]
  have h_step_49365 : ∀ i, ((b' i s : K₀) : C) = b i s := by
    intro i
    have := key ((Algebra.linearMap K₀ C).compDer (b' i)) s
    simp [Derivation.coe_comp, hb'] at this
    simpa using this
  have := key (u.compAlgebraMap K₀) s
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [IntermediateField.algebraMap_apply] at this
  rw [this]
  simp [h_step_49365]

theorem derivation_sum_ne_zero_of_intermediate_field_lem (K₀ : IntermediateField ℚ C)
    (hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤)
    (hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e)) {p m' : ℕ} (V : Fin p → Fin m' → K₀) (z : Fin m' → K₀)
    (aux_sym_8036 : ∃ D : Derivation E C C, D ≠ 0)
    (hinj : ∀ D : Derivation E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0)
    (h_step_48534 : ∀ D, AuxNs2099 (fun (D : Derivation E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0) :
    (∃ D : Derivation ℚ K₀ K₀, D ≠ 0) ∧ (∀ D : Derivation ℚ K₀ K₀, (∀ i, ∑ l, V i l * D (z l) = 0) → D = 0) ∧
      ∀ D : Derivation ℚ K₀ K₀, (∀ u : Derivation ℚ K₀ K₀, ∃ s : Derivation ℚ K₀ K₀,
        ∀ i, D (∑ l, V i l * u (z l)) = ∑ l, V i l * s (z l)) → D = 0 := by
  obtain ⟨m, ξ, hξ⟩ := hfg
  obtain ⟨n, t, ht⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (E := ℚ) (C := K₀) (K := K₀) hξ
  obtain ⟨b', hb'⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (E := ℚ) (C := K₀) (K := K₀) ht
  have hres : ∀ (u : Derivation E C C) (s : K₀), u (s : C) = ∑ i, u (t i : C) * (b' i s : C) :=
    fun u s => sum_eq_lem_664 K₀ ht b' hb' (u.restrictScalars ℚ) s
  have hW : ∀ (Δ : Derivation E C C) (δ : Derivation ℚ K₀ K₀), (∀ s : K₀, Δ (s : C) = (δ s : C)) →
      ∀ i, ∑ l, (V i l : C) * Δ (z l : C) = ((∑ l, V i l * δ (z l) : K₀) : C) := by
    intro Δ δ h i
    push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [h]
  have h_step_29740 : ∀ (u : Derivation E C C) i,
      ∑ l, (V i l : C) * u (z l : C) = ∑ j, u (t j : C) * ((∑ l, V i l * b' j (z l) : K₀) : C) := by
    intro u i
    have h1 : ∀ l, (V i l : C) * u (z l : C) = ∑ j, (V i l : C) * (u (t j : C) * (b' j (z l) : C)) :=
      fun l => by rw [hres u (z l), Finset.mul_sum]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [IntermediateField.coe_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [IntermediateField.coe_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    obtain ⟨D, hD⟩ := aux_sym_8036
    refine hD (hinj D (funext fun i => ?_))
    rw [h_step_29740]
    simp [h (b' _)]
  · intro δ hδ
    obtain ⟨Δ, hΔ⟩ := aux_lem_544 K₀ hE δ
    have h0 : Δ = 0 := hinj Δ (funext fun i => by rw [hW Δ δ hΔ i, hδ i]; simp)
    ext s
    rw [← hΔ, h0]
    simp
  · intro δ hδ
    obtain ⟨Δ, hΔ⟩ := aux_lem_544 K₀ hE δ
    choose S hS using fun j => hδ (b' j)
    choose B hB using fun j => aux_lem_544 K₀ hE (b' j)
    choose B' hB' using fun j => aux_lem_544 K₀ hE (S j)
    have h0 : Δ = 0 := by
      refine h_step_48534 Δ fun u => ⟨∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j), funext fun i => ?_⟩
      show Δ (∑ l, (V i l : C) * u (z l : C)) =
        ∑ l, (V i l : C) * (∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j)) (z l : C)
      have hR : ∑ l, (V i l : C) * (∑ j, (Δ (u (t j : C)) • B j + u (t j : C) • B' j)) (z l : C) =
          ∑ j, (Δ (u (t j : C)) * ((∑ l, V i l * b' j (z l) : K₀) : C) +
            u (t j : C) * ((∑ l, V i l * S j (z l) : K₀) : C)) := by
        simp_rw [sum_eq_of_derivation_lem_32, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hW _ _ (hB j) i, ← hW _ _ (hB' j) i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hR, h_step_29740 u i, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, hΔ, hS j i, smul_eq_mul, smul_eq_mul]
      ring
    ext s
    rw [← hΔ, h0]
    simp

end Transfer

theorem of_intermediate_field_number_field_lem_5 (h_step_47016 : auxDef_8874) {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : AuxNs70 ρ) (ω : AuxNs3590 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    {E C : Type} [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] {o : Fin (r + 1)} {y : Fin (r + 1) → C} (hy : ω.auxDef_5983 o y) {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (aux_sym_8036 : ∃ D : Derivation E C C, D ≠ 0)
    (hinj : ∀ D : Derivation E C C, (fun i => ∑ a, lam i a • ω.aux_sym_42 a o y D) = 0 → D = 0)
    (h_step_48534 : ∀ D, AuxNs2099 (fun (D : Derivation E C C) i => ∑ a, lam i a • ω.aux_sym_42 a o y D) D → D = 0)
    (F : IntermediateField k E) [FiniteDimensional k F] (hd : intermediateFieldMvpolyAevalDef_7 F y) : False := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap E C).injective
  haveI : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e) := fun e => (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let aux_sym_6869 := Module.finBasis ℚ k
  let γ₀ : Fin (finrank ℚ k + p * ω.g) → E := Fin.append (fun i => algebraMap k E (aux_sym_6869 i))
    fun t => lam (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let h_step_47867 : Fin (finrank ℚ k + p * ω.g) → E := fun j => if γ₀ j = 0 then 1 else γ₀ j
  let γ : Fin (finrank ℚ k + p * ω.g) → C := fun j => algebraMap E C (h_step_47867 j)
  have hγ : ∀ j, γ j ≠ 0 := fun j => by
    simp only [γ, h_step_47867, ne_eq, map_eq_zero_iff _ (algebraMap E C).injective]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  have h_step_40705 : ∀ j, IsAlgebraic ℚ (γ j) := fun j => hE _
  have h_step_41139 : ∀ j, algebraMap E C (γ₀ j) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro j
    by_cases h : γ₀ j = 0
    · rw [h, map_zero]; exact zero_mem _
    · exact Algebra.subset_adjoin ⟨j, by simp [γ, h_step_47867, h]⟩
  have aux_sym_6910 : ∀ i a, algebraMap E C (lam i a) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro i a
    have h := h_step_41139 (Fin.natAdd _ (finProdFinEquiv (i, a)))
    simp only [γ₀, Fin.append_right, Equiv.symm_apply_apply] at h
    exact h
  have hk : ∀ t : k, algebraMap k C t ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro t
    rw [← aux_sym_6869.sum_repr t, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine Subalgebra.smul_mem _ ?_ _
    simpa [γ₀, IsScalarTower.algebraMap_apply k E C] using h_step_41139 (Fin.castAdd _ i)
  have hyo : y o = 1 := hy.2.1
  set K₀ := auxDef_212 y γ with hK₀
  have hGK : Algebra.adjoin ℚ (Set.range γ) ≤ K₀.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun j => aux_mem_lem_2739 y γ j)
  have hV : ∀ i l, ∑ a, algebraMap E C (lam i a) * aeval y (ω.c a o l) ∈ K₀ := fun i l =>
    sum_mem fun a _ => mul_mem (hGK (aux_sym_6910 i a))
      (aux_sym_8037 K₀.toSubalgebra (fun t => hGK (hk t)) (aux_mem_lem_429 y γ) _)
  let V : Fin p → Fin (r + 1) → K₀ := fun i l => ⟨_, hV i l⟩
  let z : Fin (r + 1) → K₀ := fun l => ⟨y l, aux_mem_lem_429 y γ l⟩
  have h_step_16462 : ∀ D : Derivation E C C,
      (fun i => ∑ a, lam i a • ω.aux_sym_42 a o y D) = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    simp only [AuxNs3590.aux_sym_42, Algebra.smul_def, Finset.mul_sum, V, z, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, intermediate_field_eq_lem_25 γ hyo⟩
  obtain ⟨h_step_43780, h_step_3091, h_step_37870⟩ := derivation_sum_ne_zero_of_intermediate_field_lem K₀ hfg hE V z aux_sym_8036
    (fun D hD => hinj D (by rw [h_step_16462]; exact hD)) (fun D hD => h_step_48534 D (by rw [funext h_step_16462]; exact hD))
  have hK : (⊤ : IntermediateField ℚ K₀).FG := by
    obtain ⟨m, ξ, hξ⟩ := hfg
    exact ⟨Finset.univ.image ξ, by simpa using hξ⟩
  obtain ⟨n, aux_sym_1508, J, hn, -, hind⟩ := derivation_matrix_ne_zero_of_intermediate_field_lem hK V z h_step_43780 h_step_3091 h_step_37870
  refine of_number_field_alg_hom_lem_5 h_step_47016 (aux_sym_352 y γ o hyo hγ aux_sym_1508) hn (fun _ => ⟨rfl, rfl⟩)
    (fun s => (Matrix.of fun i j => ∑ l, V (J s i) l * aux_sym_1508 j (z l)).det) (fun s => ?_) hind ?_
  · refine matrix_det_of_derivation_lem_9 (aux_sym_352 y γ o hyo hγ aux_sym_1508) 
      (fun (i : Fin n) (D : Derivation ℚ K₀ K₀) => ∑ l, V (J s i) l * D (z l)) fun b q i => ?_
    obtain ⟨h_step_3152, c, hc0, hc⟩ := aux_ne_zero_lem_1034 hyo hγ h_step_40705 b
    have h_step_32086 : Algebra.adjoin ℚ (Set.range γ) ≤ aux_sym_9361 y γ o b :=
      Algebra.adjoin_le (Set.range_subset_iff.2 h_step_3152)
    have hsK : ∀ l, y l / y c ∈ K₀ := fun l =>
      div_mem (aux_mem_lem_429 y γ l) (aux_mem_lem_429 y γ c)
    have h_step_44942 : ∀ l, ∑ a, algebraMap E C (lam (J s i) a) * aeval (fun j => y j / y c) (ω.c a c l) ∈
        aux_sym_9361 y γ o b := fun l =>
      sum_mem fun a _ => mul_mem (h_step_32086 (aux_sym_6910 _ a)) (aux_sym_8037 _ (fun t => h_step_32086 (hk t)) hc _)
    have hRK : ∀ l, ∑ a, algebraMap E C (lam (J s i) a) * aeval (fun j => y j / y c) (ω.c a c l) ∈ K₀ :=
      fun l => sum_mem fun a _ => mul_mem (hGK (aux_sym_6910 _ a)) (aux_sym_8037 K₀.toSubalgebra (fun t => hGK (hk t)) hsK _)
    refine ⟨r + 1, fun l => ⟨_, hRK l⟩, fun l => ⟨_, hsK l⟩, fun l => ⟨1, ?_, ?_⟩,
      fun l => (iff_of_derivation_lem_5 hyo hγ aux_sym_1508 b ⟨_, hsK l⟩).2 (hc l), fun D => ?_⟩
    · exact (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top
    · exact mul_mem (Subtype.mem _) ((iff_of_derivation_lem_5 hyo hγ aux_sym_1508 b ⟨_, hRK l⟩).2 (h_step_44942 l))
    · obtain ⟨D', rfl⟩ : ∃ D' : Derivation ℚ K₀ K₀, D' = D := ⟨D, rfl⟩
      obtain ⟨Δ, hΔ⟩ := aux_lem_544 K₀ hE D'
      apply Subtype.val_injective
      have h1 := congrFun (h_step_16462 Δ) (J s i)
      have h2 : ∀ a, ω.aux_sym_42 a o y Δ = ∑ l, aeval (fun j => y j / y c) (ω.c a c l) * Δ (y l / y c) := by
        intro a
        have := AuxNs3590.aeval_sum_mem_of_derivation_lem hρ hy hc0 a (Δ.restrictScalars k)
        simpa [hΛ c, Derivation.coe_restrictScalars] using this
      show ((∑ l, V (J s i) l * D' (z l) : K₀) : C) =
        ((∑ l, (⟨_, hRK l⟩ : K₀) * D' ⟨y l / y c, hsK l⟩ : K₀) : C)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
      rw [← h1]
      simp only [Algebra.smul_def, h2, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  · refine number_field_alg_hom_exists_of_intermediate_field_lem F y hd h_step_47867 (auxDef_212 y γ).val.toRingHom fun t => ?_
    obtain ⟨t, rfl⟩ : ∃ t' : K₀, t' = t := ⟨t, rfl⟩
    have ht : (t : C) ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim y γ)) := t.2
    rw [IntermediateField.mem_adjoin_iff_div] at ht
    obtain ⟨a, ha, b, hb, hab⟩ := ht
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
    obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hb
    by_cases hQ : aeval (Sum.elim y γ) Q = 0
    · refine ⟨0, 1, by simp, ?_⟩
      change (t : C) * _ = _
      rw [hab, hQ]
      simp
    · exact ⟨P, Q, hQ, by change (t : C) * _ = _; rw [hab]; exact div_mul_cancel₀ _ hQ⟩

end AuxNs4535

theorem aux_lem_10634 : AuxNs4535 := by
  intro h_step_47016 k _ _ r ι ρ hρ ω hΛ E C _ _ _ _ _ _ _ o y hy p lam w aux_sym_8036 hinj h_step_48534 F hF hd
  exact AuxNs4535.of_intermediate_field_number_field_lem_5 h_step_47016 hρ ω hΛ hy lam aux_sym_8036 hinj h_step_48534 F hd

end AuxNs3019.AuxNs3294
