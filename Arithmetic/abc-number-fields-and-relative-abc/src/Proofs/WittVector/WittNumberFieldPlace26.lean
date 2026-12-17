import Proofs.WittVector.WittNumberFieldPlace25
import Proofs.WittVector.WittNumberFieldMvpoly62
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def AuxNs2862 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (AuxNs536 K n (α ⊕ β)), 𝒳 ≤ submoduleDef_45 p _ K 1 k ∧ 𝒳 ≤ submoduleDef_45 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 k,
        aux_sym_5221 p K n den ^ E * (Q - coeffDef_24 p K n u ^ a * B) ∈
      aux_sym_8787 p K n k (rel p K n den num) * submoduleDef_45 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      aux_sym_5221 p K n den ^ E * aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ aux_sym_8787 p K n k (rel p K n den num)) * submoduleDef_45 p _ K 1 k

def AuxNs409 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → AuxNs536 K n (α ⊕ β)) (A : Fin m → AuxNs536 K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ submoduleDef_45 p _ K τ γ ∧ P i ∈ submoduleDef_45 p _ K 1 k ∧ R i ∈ submoduleDef_45 p _ K 1 k ∧ A i ∈ submoduleDef_45 p _ K 1 k ∧
      auxDef_2247 p K n den num (P i - coeffDef_24 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    auxDef_2247 p K n den num (aux_sym_5221 p K n den * aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

structure AuxNs6790 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : aux_sym_7133 F ≤ ρ * J
  small : ∀ g, aux_sym_2211 (c g) ≤ ρ * J
  size : ∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k
  aux_sym_3930 : aux_sym_636 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, aux_sym_636 c (z ∘ .inl) den * z (.inr l) = aux_sym_636 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ aux_sym_17 M ≤ k * J

def AuxNs1135 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, aux_sym_2211 (H.coeff a) ≤ r) ∧ eval y H = 0

def AuxNs5867 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AuxNs6790 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        a * aux_sym_17 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p),
      aux_sym_5221 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      AuxNs2862 p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def auxDef_6669 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ aux_sym_2211 (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def numberFieldPlaceDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ aux_sym_7133 F ∧ ∀ x y : 𝓞 F,
  aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y ∧ aux_sym_2211 (x + y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 ∧ aux_sym_2211 (-x) = aux_sym_2211 x ∧ 0 ≤ aux_sym_2211 x ∧
  (y ≠ 0 → aux_sym_2211 x ≤ aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y) ∧ ht (x : F) ≤ aux_sym_2211 x ∧
  aux_sym_17 (Algebra.norm ℤ x) ≤ finrank ℚ F * aux_sym_2211 x ∧
  (x ≠ 0 → aux_sym_17 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (aux_sym_2211 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ,
      aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n

abbrev auxDef_117 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def mvpolyDef_41 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (auxDef_117 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev aux_sym_311 (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev auxDef_230 (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def aux_sym_311.aux_decl_360 {ι φ : Type} (f : φ) (s : Bool) : aux_sym_311 ι φ :=
  .inr (.inl (f, if s then 1 else 0))
def aux_sym_311.aux_sym_167 {σ ν φ : Type} (o : Option σ) : aux_sym_311 (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def auxDef_8776 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : aux_sym_311 ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (aux_sym_311.aux_decl_360 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def AuxNs5676 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : aux_sym_280 γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
    (num : auxDef_230 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_311 ι φ → R),
    (IsUnit (aux_sym_636 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → mvpolyPolyEvalDef_14 c t Θ 𝒜.W = 0 →
      let D := aux_sym_636 c t 𝒜.D
      let β := fun f => mvpolyPolyEvalDef_14 c t Θ (𝒜.β f)
      (IsUnit (aux_sym_636 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
          (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (aux_sym_311.aux_decl_360 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (auxDef_8776 A x D β 2 true)) ∧
      aux_sym_636 c' x den * x (.inl none) ^ e * ∏ f, β f =
        aux_sym_636 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * auxDef_8776 A x D β 2 true ∧
      (IsUnit (aux_sym_636 c' x den) → ∀ w : auxDef_230 ζ φ → R,
          (∀ l, aux_sym_636 c' x den * w l = aux_sym_636 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (aux_sym_311.aux_decl_360 f s) * mvpolyPolyEvalDef_14 c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * auxDef_8776 A x D β 2 true =
          x (.inr (.inr 0)) * (auxDef_8776 A x D β 3 false + w none * auxDef_8776 A x D β 2 true))

end aux_sym_5167.V.aux_sym_309

end

end

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309.AuxNs6365
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V

variable {p : ℕ} [Fact p.Prime]

def wittRingHomDef_4 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_25 {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittRingHomDef_4 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def auxDef_7583 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : AuxNs536 K n ι :=
  (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def aux_sym_1010 {ι : Type} (hn : 0 < n) (l : ι) : aux_sym_384 fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem coeff_lem_32 {ι : Type} (hn : 0 < n) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 = X (aux_sym_1010 hn l) := by
  simp [aux_sym_3790, hn, aux_sym_1010]

omit [Fact p.Prime] in
theorem coeff_eq_lem_25 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : aux_sym_3628 p ι S)
    (l : ι) :
    ev K _ x ((aux_sym_3790 p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [coeff_lem_32 hn]
  exact aux_lem_23598 (K := K) x _

theorem aux_eq_lem_2330 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : aux_sym_3628 p ι S)
    (l : ι) :
    ev K _ x (auxDef_7583 p K n l) = wittRingHomDef_4 p n S (x l) := by
  rw [auxDef_7583, map_pow, coeff_eq_lem_25 hn, coeff_eq_of_witt_lem_25]

theorem aux_mem_lem_555 {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    auxDef_7583 p K n l ∈ submoduleDef_45 p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [auxDef_7583, coeff_lem_32 hn, X_pow_eq_monomial]
  refine aux_sym_6919.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [aux_sym_3308, aux_sym_1010, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem aux_mem_lem_1088 {ι : Type} (hn : 0 < n) (l : ι) :
    auxDef_7583 p K n l ∈ submoduleDef_45 p (fun _ : ι => n) K 1 1 :=
  aux_mem_lem_555 hn 1 l

theorem aux_sym_3449 {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : AuxNs536 K n ι} (h : A ∈ submoduleDef_45 p _ K ω a)
    (hab : a ≤ b) :
    A ∈ submoduleDef_45 p _ K ω b :=
  aux_sym_6919.2 fun c hc => (aux_sym_6919.1 h c hc).trans hab

theorem aux_mem_lem_2085 {ι : Type} {ω : ι → ℝ} {A : AuxNs536 K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ submoduleDef_85 p _ K 1 c) : A ∈ submoduleDef_45 p _ K ω (t₀ * c) := by
  refine AuxNs2845.aux_mem_lem_966 (ω' := fun _ => t₀) hω le_rfl (aux_sym_6919.2 fun a ha => le_of_eq ?_)
  rw [← aux_iff_lem_956.1 h a ha]
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem prod_mem_lem_31 {ι α : Type} (s : Finset α) (A : α → AuxNs536 K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ submoduleDef_45 p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ submoduleDef_45 p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_sym_3570 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem coeff_of_witt_mvpoly_lem_2 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι)
    (x : aux_sym_3628 p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (wittMvpolyRingHomDef p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (wittMvpolyRingHomDef p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [wittMvpolyRingHomDef, WittVector.map_coeff]
    · simp [wittMvpolyRingHomDef, coeff_eq_lem_25 hn]
  exact DFunLike.congr_fun h F

theorem witt_alg_hom_of_mvpoly_lem_5 {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    wittMvpolyRingHomDef p K x (specialize c F) = aux_sym_636
        (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (wittMvpolyRingHomDef p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      aux_sym_636 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [wittMvpolyRingHomDef, aux_sym_636]
  exact DFunLike.congr_fun h F

theorem of_mvpoly_lem_300 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : aux_sym_3628 p ι S)
    (h : MvPolynomial ι K) : ev K _ x (aux_sym_2528 p (fun _ : ι => n) K h) =
        aeval (fun l => wittRingHomDef_4 p n S (x l)) h := by
  have : (ev K _ x).comp (aux_sym_2528 p (fun _ : ι => n) K) = aeval fun l => wittRingHomDef_4 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, aux_sym_2528, aeval_X, aeval_X]
    show ev K _ x (auxDef_7583 p K n l) = _
    exact aux_eq_lem_2330 hn x l
  exact DFunLike.congr_fun this h

theorem coeff_mem_of_witt_mvpoly_lem_5 [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      submoduleDef_45 p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((wittRingHomDef_4 p n (AuxNs536 K n α)).comp (WittVector.map (algebraMap K (AuxNs536 K n α))))
        (fun a => auxDef_7583 p K n a) F := by
    rw [← coeff_eq_of_witt_lem_25, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((wittRingHomDef_4 p n (AuxNs536 K n α)).comp (WittVector.map (algebraMap K (AuxNs536 K n α))))
      (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [coeff_eq_of_witt_lem_25, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (aux_sym_3449 (prod_mem_lem_31 _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => aux_mem_lem_1507 (aux_mem_lem_1088 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def aux_sym_45 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem le_of_mvpoly_lem_28 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem aux_sym_301 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (aux_sym_45 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := le_of_mvpoly_lem_28 he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_eq_lem_106 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (aux_sym_45 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [aux_sym_45, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := le_of_mvpoly_lem_28 he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
        Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem ne_zero_of_mvpoly_lem_31 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    aux_sym_45 e h ≠ 0 := by
  intro H
  have := aeval_eq_lem_106 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
      (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem of_witt_mvpoly_lem_8 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : AuxNs536 K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : aux_sym_3628 p (α ⊕ β) S),
      (wittMvpolyRingHomDef p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyRingHomDef p K (x ∘ Sum.inl) den * x (.inr l) = wittMvpolyRingHomDef p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    auxDef_2247 p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have aux_sym_5060 : ∀ F, wittMvpolyRingHomDef p K (aux_sym_3628.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (wittMvpolyRingHomDef p K (x ∘ Sum.inl) F) := by
    intro F
    have : wittMvpolyRingHomDef p K (aux_sym_3628.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (wittMvpolyRingHomDef p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [wittMvpolyRingHomDef, WittVector.map_coeff]
      · simp [wittMvpolyRingHomDef, aux_sym_3628.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (aux_sym_3628.map (j : S →+* AlgebraicClosure S) x)
    (by rw [aux_sym_5060, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [aux_sym_5060, aux_sym_5060, ← hrel l, map_mul]; rfl)
  rw [← aux_eq_lem_16167] at key
  exact hj (by rw [key, map_zero])

theorem aux_eq_lem_7217 {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_ne_zero_of_witt_lem {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem aux_injective_lem_175 {σ ν φ : Type} :
    Function.Injective (aux_sym_311.aux_sym_167 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [aux_sym_311.aux_sym_167]

def aux_sym_7033 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → aux_sym_311 ι φ ⊕ auxDef_230 ζ φ
  | none => .inl (aux_sym_311.aux_decl_360 f s)
  | some i => .inr (some (f, s, i))

theorem aux_injective_lem_285 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (aux_sym_7033 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [aux_sym_7033]

section AuxNs5246
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def sumDef_153 (j : Fin 4) (s : Bool) (R' : φ → AuxNs536 K n (Option ζ)) :
    AuxNs536 K n (aux_sym_311 ι φ ⊕ auxDef_230 ζ φ) :=
  ∑ f, auxDef_7583 p K n (.inl (.inr (.inl (f, j)))) * pull p K n (aux_sym_7033 s f) (R' f)

def optionDef_148 (R' : φ → AuxNs536 K n (Option ζ)) : AuxNs536 K n (aux_sym_311 ι φ ⊕ auxDef_230 ζ φ) :=
  auxDef_7583 p K n (.inl (.inr (.inr 1))) * sumDef_153 p K n 2 true R'

def optionDef_149 (R' : φ → AuxNs536 K n (Option ζ)) : AuxNs536 K n (aux_sym_311 ι φ ⊕ auxDef_230 ζ φ) :=
  sumDef_153 p K n 3 false R' + auxDef_7583 p K n (.inr none) * sumDef_153 p K n 2 true R'

def auxDef_1304 {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ aux_sym_311 (σ ⊕ ν) φ) ℤ)
    (A' : AuxNs536 K n (Option σ)) : AuxNs536 K n (aux_sym_311 (σ ⊕ ν) φ) :=
  (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n aux_sym_311.aux_sym_167 A'
end AuxNs5246

end aux_sym_5167.V.aux_sym_309.AuxNs6365

namespace aux_sym_5167.V.aux_sym_309
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V AuxNs6365

end aux_sym_5167.V.aux_sym_309

end

end

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open MvPolynomial

namespace AuxNs6693

theorem aux_eq_lem_8506 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    aux_sym_636 c x (X v) = Sum.elim c x v := by
  simp [aux_sym_636]

theorem coeff_eval_eq_of_mvpoly_lem_10 {γ ι ζ φ : Type} (𝒜 : aux_sym_280 γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : mvpolyPolyEvalDef_14 c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_14 c t Θ q = aux_sym_636 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = aux_sym_636 c t (-𝒜.W.coeff 0) := by
    rw [mvpolyPolyEvalDef_14, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, mvpolyPolyEvalDef_14, Polynomial.eval₂_at_apply]

theorem aux_iff_lem_1226 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u)
    (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem aux_iff_lem_1916 {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [aux_iff_lem_1226 hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end AuxNs6693

end aux_sym_5167.V.aux_sym_309

end

end
