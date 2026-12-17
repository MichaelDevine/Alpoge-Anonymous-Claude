import Proofs.WittVector.WittNumberFieldMvpoly62
import Proofs.WittVector.WittMvpolyPrime21
import Proofs.Galois.GaloisIntermediateFieldNumberField40

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

def auxDef_5219 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : aux_sym_384 fun _ : σ => n) : aux_sym_384 fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem aux_injective_lem_57 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (auxDef_5219 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : aux_sym_384 fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : aux_sym_384 fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem finsupp_eq_lem_122 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : aux_sym_87 fun _ : σ => n) :
    aux_sym_377 p ω (Finsupp.mapDomain (auxDef_5219 n e) a) = aux_sym_377 p (ω ∘ e) a := by
  simp only [aux_sym_377, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : aux_sym_384 fun _ : ι => n) (c : ℕ) =>
      c • (ω i.1.1 * aux_sym_3308 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem finsupp_of_mvpoly_lem {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (aux_sym_384 fun _ : σ => n) R} {b : aux_sym_87 fun _ : ι => n}
    (hb : b ∈ (rename (auxDef_5219 n e) A).support) : ∃ a ∈ A.support, b =
        Finsupp.mapDomain (auxDef_5219 n e) a := by
  classical
  rw [support_rename_of_injective (aux_injective_lem_57 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem aux_mem_lem_1961 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : AuxNs536 K n σ}
    (hA : A ∈ submoduleDef_45 p _ K (ω ∘ e) γ) : rename (auxDef_5219 n e) A ∈ submoduleDef_45 p _ K ω γ := by
  refine aux_sym_6919.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := finsupp_of_mvpoly_lem he hb
  rw [finsupp_eq_lem_122]
  exact aux_sym_6919.1 hA a ha

theorem aux_mem_lem_1543 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : AuxNs536 K n σ}
    (hA : A ∈ submoduleDef_52 p _ K (ω ∘ e) γ) : rename (auxDef_5219 n e) A ∈ submoduleDef_52 p _ K ω γ := by
  refine aux_iff_lem_1923.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := finsupp_of_mvpoly_lem he hb
  rw [finsupp_eq_lem_122]
  exact aux_iff_lem_1923.1 hA a ha

omit [Fact p.Prime] in
theorem coeff_lem_79 {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (auxDef_5219 n e) ((aux_sym_3790 p (fun _ : σ => n) R s).coeff j) =
        (aux_sym_3790 p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem mvpoly_coeff_of_ring_hom_lem {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((aux_sym_3790 p (fun _ : σ => n) R s).coeff j) =
        (aux_sym_3790 p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [aux_sym_3790, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem aux_eq_lem_10633 (e : σ → ι) : pull p K n e = rename (auxDef_5219 n e) := by
  refine algHom_ext fun v => ?_
  have aux_sym_6589 : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [aux_sym_3790, WittVector.coeff_mk, aux_sym_6589, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem aux_lem_13604 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : aux_sym_3628 p ι S) (A : AuxNs536 K n σ) :
    ev K _ x (rename (auxDef_5219 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem aux_lem_3436 {κ : Type} (e : σ → ι) (r : aux_sym_3628 p κ (AuxNs536 K n σ)) (F : AuxNs536 K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i =>
        WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def mvpolyRingHomDef_9 (e : σ → ι) : AuxStruct4 (AuxNs536 K n σ) (fun _ : σ => n) →+* AuxStruct4 (AuxNs536 K n ι) (fun _ : ι => n) :=
  (rename (R := AuxNs536 K n ι) (auxDef_5219 n e)).toRingHom.comp
      (MvPolynomial.map (rename (R := K) (auxDef_5219 n e)).toRingHom)

theorem aux_eq_lem_7521 (e : σ → ι) (A : AuxNs536 K n σ) :
    aux_sym_1175 p _ K (rename (auxDef_5219 n e) A) = mvpolyRingHomDef_9 K e (aux_sym_1175 p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (mvpolyRingHomDef_9 K e)
      (aux_sym_3628.map (C : AuxNs536 K n σ →+* AuxStruct4 (AuxNs536 K n σ) (fun _ : σ => n))
      (aux_sym_3790 p (fun _ : σ => n) K) s) = aux_sym_3628.map (C : AuxNs536 K n ι →+* AuxStruct4 (AuxNs536 K n ι) (fun _ : ι => n))
      (aux_sym_3790 p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [aux_sym_3628.map, WittVector.map_coeff, mvpolyRingHomDef_9, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, coeff_lem_79]
  have h₂ : ∀ s : σ, WittVector.map (mvpolyRingHomDef_9 K e) (aux_sym_3790 p (fun _ : σ => n) (AuxNs536 K n σ) s) =
      aux_sym_3790 p (fun _ : ι => n) (AuxNs536 K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, mvpolyRingHomDef_9, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
    rw [mvpoly_coeff_of_ring_hom_lem, coeff_lem_79]
  have key : (aux_sym_1175 p (fun _ : ι => n) K).toRingHom.comp (rename (auxDef_5219 n e)).toRingHom =
      (mvpolyRingHomDef_9 K e).comp (aux_sym_1175 p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [mvpolyRingHomDef_9, aux_sym_1175, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, aux_sym_1175, ev,
          aeval_X]
      rw [← WittVector.map_coeff (mvpolyRingHomDef_9 K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem finsupp_eq_lem_109 {e : σ → ι} (he : Function.Injective e) (I : aux_sym_87 fun _ : σ => n) (A : AuxNs536 K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (auxDef_5219 n e) I) (pull p K n e A) := by
  rw [aux_eq_lem_10633]
  show rename (auxDef_5219 n e) ((aux_sym_1175 p _ K A).coeff I) = (aux_sym_1175 p _ K (rename (auxDef_5219 n e) A)).coeff _
  rw [aux_eq_lem_7521]
  simp only [mvpolyRingHomDef_9, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (aux_injective_lem_57 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem eq_of_mvpoly_lem_95 [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (aux_sym_2528 p _ K h) = aux_sym_2528 p _ K (rename e h) := by
  rw [aux_eq_lem_10633]
  have key : (rename (auxDef_5219 n e)).comp (aux_sym_2528 p (fun _ : σ => n) K) =
      (aux_sym_2528 p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, aux_sym_2528, aeval_X, rename_X, map_pow, coeff_lem_79]
  exact DFunLike.congr_fun key h

theorem le_of_witt_lem_10 {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : aux_sym_3628 p κ (AuxNs536 K n σ))
    (r' : aux_sym_3628 p κ' (AuxNs536 K n ι)) (k : ℕ) (aux_sym_7719 : Function.Injective e')
    (hr : ∀ i, aux_sym_5167.aux_sym_10678.Core.AuxNs4661 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (aux_sym_5167.aux_sym_8787 p K n k r).map (pull p K n e).toLinearMap ≤ aux_sym_5167.aux_sym_8787 p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (auxDef_5219 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact aux_mem_lem_1543 p K aux_sym_7719 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact aux_mem_lem_1961 p K aux_sym_7719 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [aux_lem_13604, aux_lem_3436]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end aux_sym_5167.aux_sym_10678.AuxNs2322

theorem aux_sym_5167.aux_sym_10678.AuxNs2322.aux_sym_6574 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    aux_sym_5167.aux_sym_10678.AuxNs243.wittDef_12 p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (auxDef_5219 n e) I, ?_, fun A =>
      finsupp_eq_lem_109 p K he I A⟩,
    fun S _ _ x A => by rw [aux_eq_lem_10633]; exact aux_lem_13604 p K e x A, fun h => eq_of_mvpoly_lem_95 p K e h,
    fun e' r r' k aux_sym_7719 hr => le_of_witt_lem_10 p K e e' r r' k aux_sym_7719 hr⟩
  · rw [aux_eq_lem_10633]
    exact aux_mem_lem_1961 p K he τ γ hA
  · rw [finsupp_eq_lem_122, Pi.one_comp]

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

def aux_sym_8158 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : aux_sym_87 dep) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) I

def auxDef_1441 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (aux_sym_87 dep) :=
  (aux_le_lem_6122 (p := p) (dep := dep) b).toFinset

def auxDef_12375 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (aux_sym_87 dep) :=
  (auxDef_1441 p dep t).filter fun I => aux_sym_377 p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def coeffOptionSumDef {ζ : Type} (k : ℕ) (R : AuxNs536 K n ζ) : AuxNs536 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aux_sym_3790 p (fun _ : Option ζ => n) K none).coeff
      0 ^ (n * (p ^ (n - 1) * k - aux_sym_8158 p a)) *
    ev K _ (fun w => aux_sym_3790 p (fun _ : Option ζ => n) K (some w) * wittPrimeFinsetDef_7 n
        (aux_sym_3790 p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

end

end aux_sym_5167.aux_sym_10678.AuxNs2322

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def submoduleDef_112 {ι κ : Type} (w : ℝ) (r : aux_sym_3628 p κ (AuxNs536 K n ι)) : Submodule K (AuxNs536 K n ι) :=
  (submoduleDef_85 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def wittDef_19 : WittVector p (AuxNs536 K n (α ⊕ β)) := wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K (.inl a)) den

def auxDef_224 : aux_sym_3628 p (α ⊕ β) (AuxNs536 K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittPrimeFinsetDef_7 n (wittDef_19 p K n den)

def aux_decl_93 [Finite α] [Finite β] (t : ℕ) : AuxNs536 K n (α ⊕ β) →ₗ[K] AuxNs536 K n (α ⊕ β) :=
  ∑ I ∈ auxDef_12375 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittDef_19 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - aux_sym_8158 p I)) *
      ev K _ (auxDef_224 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end aux_sym_5167.aux_sym_10678.AuxNs2322

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

def wittPrimeCoeffDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S),
  AuxNs4661 n (D * wittPrimeFinsetDef_7 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def wittPrimeCoeffDef_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (AuxNs536 K n ι)),
  (∀ j < n, D.coeff j ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittPrimeFinsetDef_7 n D).coeff j ∈ submoduleDef_45 p _ K ω
      (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittPrimeFinsetDef_7 n D).coeff j ∈ submoduleDef_45 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def AuxNs5583 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ)
  (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      ∀ j < n,
    (wittDef_19 p K n (β := β) den).coeff j ∈ submoduleDef_45 p _ K τ
        (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ submoduleDef_45 p _ K τ
        (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def wittPrimeCoeffDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι κ : Type) (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (i : κ)
  (Z : WittVector p (AuxNs536 K n ι)) (ω : ι → ℝ) (γ : ℝ),
      (∀ j < n, Z.coeff j ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ submoduleDef_112 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * submoduleDef_45 p _ K ω
      (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def wittMvpolyPrimeDef_56 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (auxDef_224 p K n den num (.inr l)).coeff j ∈
      submoduleDef_112 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * submoduleDef_45 p _ K 1
          (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def auxDef_10221 : Prop := wittPrimeCoeffDef_9 → AuxNs5583 → wittPrimeCoeffDef_3 → wittMvpolyPrimeDef_56

def wittMvpolyPrimeDef_50 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ)
  (A : AuxNs536 K n (α ⊕ β)),
  0 < n → aux_sym_5221 p K n (β := β) den ≠ 0 → A ∈ submoduleDef_45 p _ K 1 b → auxDef_2247 p K n den num A →
  ∑ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittDef_19 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) * ev K _ (auxDef_224 p K n den num)
        (monomial I 1)) = 0

def auxDef_2854 : Prop := wittPrimeCoeffDef → wittMvpolyPrimeDef_50

def wittMvpolyPrimeDef_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ)
  (N : AuxNs536 K n α) (A : AuxNs536 K n (α ⊕ β)),
  aux_decl_93 p K n den num t (pull p K n .inl N * A) =
      pull p K n .inl N * aux_decl_93 p K n den num t A

def wittMvpolyPrimeDef_46 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ),
      0 < n → 0 < t →
  aux_decl_93 p K n den num t 1 = aux_sym_5221 p K n (β := β) den ^ (n * t)

def auxDef_7689 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : AuxNs536 K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      A ∈ submoduleDef_45 p _ K τ γ →
    aux_decl_93 p K n den num t A ∈ submoduleDef_45 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def auxDef_11064 : Prop := wittPrimeCoeffDef_9 → AuxNs5583 → auxDef_7689

def wittMvpolyPrimeDef_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → aux_sym_5221 p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : AuxNs536 K n (α ⊕ β)), t ≤ b → A ∈ submoduleDef_45 p _ K 1 b → auxDef_2247 p K n den num A →
    aux_sym_5221 p K n (β := β) den ^ (n * (b - t)) * aux_decl_93 p K n den num t A ∈
      aux_sym_8070 p K n t b (rel p K n den num) * submoduleDef_45 p _ K 1 (b + n * c * b : ℕ)

def auxDef_7030 : Prop := wittMvpolyPrimeDef_50 → wittMvpolyPrimeDef_56 → AuxNs5583 → wittMvpolyPrimeDef_26

end aux_sym_5167.aux_sym_10678.AuxNs2322

end

end

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

theorem witt_mvpoly_lem_10 (hE : wittPrimeCoeffDef) (hD : wittPrimeCoeffDef_9) (hR : AuxNs5583)
    (hW : wittPrimeCoeffDef_3)
    (hC : auxDef_10221) (hT : auxDef_2854) (hP : wittMvpolyPrimeDef_35) (h1 : wittMvpolyPrimeDef_46)
    (h_step_30612 : auxDef_11064) (hRT : auxDef_7030) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), auxDef_1888 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum h_step_36098
  exact ⟨aux_decl_93 p K n den num t, fun N A => hP p K n α β den num t N A,
      h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => h_step_30612 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum h_step_36098 b A
        hb hA hV⟩

theorem aux_lem_27563
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), auxDef_1888 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), wittMvpolyDef_5 p K n)
    (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), wittMvpolySubmoduleDef_13 p K n)
    (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), wittDef_12 p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), auxDef_132 p K n) : AuxNs210 :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n,
      hC p K n⟩

end aux_sym_5167.aux_sym_10678.AuxNs2322

end

end

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

theorem aux_lem_8447 : auxDef_10221 := by
  intro hInv aux_sym_9300 h_step_37681 p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (wittDef_19 p K n (β := β) den).coeff j ∈
      submoduleDef_45 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (aux_sym_9300 p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have aux_sym_5944 := fun j hj => (hInv p K n (α ⊕ β) 1 c (wittDef_19 p K n (β := β) den) hD j hj).2
  exact h_step_37681 p K n (α ⊕ β) β (rel p K n den num) l (-wittPrimeFinsetDef_7 n (wittDef_19 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) aux_sym_5944 j hj

end aux_sym_5167.aux_sym_10678.AuxNs2322

end

end
