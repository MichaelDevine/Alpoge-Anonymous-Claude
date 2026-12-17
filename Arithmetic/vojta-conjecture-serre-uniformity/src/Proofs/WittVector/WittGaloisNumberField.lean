module
public import Proofs.Prime.PrimeMod5
public import Proofs.MvPolynomial.MvpolyComputableCard

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField IsDedekindDomain Filter
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243

def aux_sym_388 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def AuxNs4315 (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, aux_sym_388 g (q.coeff k)
def auxDef_5707 (g : ℕ) {γ ι η ζ φ : Type} (𝒜 : aux_sym_9507 γ ι η ζ φ) : Prop :=
  aux_sym_388 g 𝒜.D ∧ AuxNs4315 g 𝒜.W ∧ (∀ f, AuxNs4315 g (𝒜.be f)) ∧ (∀ f i, AuxNs4315 g (𝒜.y f i)) ∧
    (∀ f i, AuxNs4315 g (𝒜.aux_sym_5344 f i)) ∧ (∀ f i, AuxNs4315 g (𝒜.aux_sym_7331 f i)) ∧ ∀ f i, AuxNs4315 g (𝒜.aux_sym_5578 f i)
def AuxNs4843 (g : ℕ) {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) : Prop :=
  aux_sym_388 g 𝓜.dl ∧ AuxNs4315 g 𝓜.W ∧ (∀ f, AuxNs4315 g (𝓜.el f)) ∧ (∀ f, AuxNs4315 g (𝓜.mp f)) ∧
    ∀ β, aux_sym_388 g (𝓜.P β)

theorem eventually_filter_of_mvpoly_lem_5 {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, aux_sym_388 g P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ a ∈ P.support, (P.coeff a).natAbs)]
    with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem eventually_filter_of_mvpoly_lem_4 {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : ∀ᶠ g in atTop, AuxNs4315 g q := by
  filter_upwards [eventually_ge_atTop q.natDegree,
    (Filter.eventually_all_finset q.support).2 fun k _ => eventually_filter_of_mvpoly_lem_5 (q.coeff k)] with g h₁ h₂
  refine ⟨h₁, fun k => ?_⟩
  by_cases hk : q.coeff k = 0
  · rw [hk]
    exact ⟨by simp, by simp⟩
  · exact h₂ k (Polynomial.mem_support_iff.2 hk)

theorem eventually_filter_lem_9 {γ ι η ζ φ : Type} [Finite η] [Finite ζ] [Finite φ] (𝒜 : aux_sym_9507 γ ι η ζ φ) :
    ∀ᶠ g in atTop, auxDef_5707 g 𝒜 :=
  (eventually_filter_of_mvpoly_lem_5 _).and <| (eventually_filter_of_mvpoly_lem_4 _).and <|
    (eventually_all.2 fun _ => eventually_filter_of_mvpoly_lem_4 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_filter_of_mvpoly_lem_4 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_filter_of_mvpoly_lem_4 _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_filter_of_mvpoly_lem_4 _).and
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_filter_of_mvpoly_lem_4 _)

theorem eventually_filter_lem_29 {γ Φ B : Type} [Finite Φ] [Finite B] {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) :
    ∀ᶠ g in atTop, AuxNs4843 g 𝓜 :=
  (eventually_filter_of_mvpoly_lem_5 _).and <| (eventually_filter_of_mvpoly_lem_4 _).and <|
    (eventually_all.2 fun _ => eventually_filter_of_mvpoly_lem_4 _).and <|
    (eventually_all.2 fun _ => eventually_filter_of_mvpoly_lem_4 _).and (eventually_all.2 fun _ => eventually_filter_of_mvpoly_lem_5 _)

def wittMvpolyPrimeDef_22 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : AuxNs536 K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    aux_sym_5221 p K n (β := β) den ≠ 0 → AuxStruct25 p K n den num e u k P → ∃ 𝒳, MvpolySubmoduleStruct2 p K n den num e u a t κ E k' P 𝒳
def mvpolyPrimeEvalDef_3 (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, aux_sym_17 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → AuxNs296 k Q J den → (∀ l, AuxNs296 k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, aux_sym_17 (z (.inl (u f))) / J → M ≠ 0 → aux_sym_17 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) τ γ,
        AuxStruct25 p (aux_sym_1256.aux_sym_7932 p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ AuxNs296 κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
def galoisNumberFieldRingHomDef_7 {γ σ ν η ζ φ : Type} (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) (δ n C aux_sym_6518 k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * aux_sym_17 (c g) ≤ J) → 𝒜.AuxNs1608 c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → aux_sym_3563 c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.aux_sym_7331 f i).map (aux_sym_3563 c t)).Separable) →
      M ≠ 0 → aux_sym_17 M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → aux_sym_7730 L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L))).Splits →
        (∀ f i, ((𝒜.aux_sym_7331 f i).map (aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L))).Splits) → aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.aux_decl_460 c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.aux_sym_5721 c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.aux_sym_529 c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.aux_sym_6848 (cls q) = false → δ < (q : ℕ) ∧ ∀ i, AuxNs4222 (w q) (𝒜.aux_sym_1878 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.aux_sym_5721 c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.aux_sym_529 c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (aux_sym_7136 (w q) q (𝒜.aux_decl_460 c t ϑ (cls q)) - 1 - if 𝒜.aux_sym_6848 (cls q) then (C * (aux_sym_6518 + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.aux_decl_460 c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : σ => n) (R : φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, R f ∈ submoduleDef_45 p _ _ 1 k ∧
              R f ∈ submoduleDef_45 p _ _ (Sum.elim 0 1) aux_sym_6518 ∧ 𝒜.AuxNs781 c p n f Q₀ (R f)) →
        AuxNs297 κ m J fun l => t (.inl l)
def galoisNumberFieldRingHomDef_4 {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) (k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * aux_sym_17 (c g) ≤ J) → 𝓜.AuxNs1608 c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → aux_sym_3563 c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (aux_sym_3563 c t)).Separable) →
      E ≠ 0 → Q * aux_sym_17 E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → aux_sym_7730 L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (aux_sym_3563 c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (aux_sym_3563 c fun i => (t i : L))).Splits) → aux_sym_7206 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, AuxNs4222 (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (aux_sym_7136 (w q) q (𝓜.val c t ϑ (𝓜.aux_sym_4184 (β q))) - 𝓜.aux_decl_401 c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.aux_sym_4184 βi))‖ →
        AuxNs297 κ m J t

def AuxNs976 (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card α + Fintype.card β + Fintype.card σ + Fintype.card φ ≤ g →
    mvpolyPrimeEvalDef_3 α β σ φ n k (aux_sym_10288 g) m (aux_sym_7575 g m) (aux_sym_7575 g m)
def AuxNs1275 (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ ≤ g →
    mvpolyPrimeLogDef_11 σ ν ζ φ n k (aux_sym_10288 g) m (aux_sym_7575 g m) (aux_sym_7575 g m)
def AuxNs625 (aux_sym_7170 : ℕ → ℕ → ℕ) (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (δ n : ℕ) (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ) (aux_sym_6518 k g m : ℕ), 0 < n → 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.aux_sym_7331 f i).natDegree ≤ δ) →
    δ + n + aux_sym_6518 + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ +
      Fintype.card φ ≤ g → auxDef_5707 g 𝒜 → galoisNumberFieldRingHomDef_7 𝒜 δ n (aux_sym_7170 δ n) aux_sym_6518 k (aux_sym_10288 g) m (aux_sym_7575 g m) (aux_sym_7575 g m)
def AuxNs3934 (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (k g m : ℕ), 0 < s → 0 < k →
    s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g → AuxNs4843 g 𝓜 →
    galoisNumberFieldRingHomDef_4 𝓜 k (aux_sym_10288 g) m (aux_sym_7575 g m) (aux_sym_7575 g m)

theorem aux_iff_lem_1695 : wittMvpolyPrimeDef_2 ↔ ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, wittMvpolyPrimeDef_22 s n k t a κ E k' :=
  Iff.rfl

variable {aux_sym_7170 : ℕ → ℕ → ℕ} {aux_sym_10288 : ℕ → ℕ} {aux_sym_7575 : ℕ → ℕ → ℕ}

theorem AuxNs976.aux_sym_8214 (h : AuxNs976 aux_sym_10288 aux_sym_7575) : AuxNs2143 :=
  fun α β σ φ _ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h α β σ φ n k _ m hn hk le_rfl⟩⟩

theorem AuxNs1275.aux_decl_298 (h : AuxNs1275 aux_sym_10288 aux_sym_7575) : aux_sym_7729 :=
  fun σ ν ζ φ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h σ ν ζ φ n k _ m hn hk le_rfl⟩⟩

theorem AuxNs625.aux_lem_23339 (h : AuxNs625 aux_sym_7170 aux_sym_10288 aux_sym_7575) : galoisNumberFieldPolyDef_9 := by
  intro δ n hn
  refine ⟨aux_sym_7170 δ n, fun γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 aux_sym_6518 k hk hW hm => ?_⟩
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (δ + n + aux_sym_6518 + k + Fintype.card γ + Fintype.card σ + Fintype.card ν +
    Fintype.card η + Fintype.card ζ + Fintype.card φ)).and (eventually_filter_lem_9 𝒜)).exists
  exact ⟨_, fun m => ⟨_, _, h δ n γ σ ν η ζ φ 𝒜 aux_sym_6518 k g m hn hk hW hm hg hb⟩⟩

theorem AuxNs3934.aux_sym_4658 (h : AuxNs3934 aux_sym_10288 aux_sym_7575) : complexDef_624 := by
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B)).and
    (eventually_filter_lem_29 𝓜)).exists
  exact ⟨_, fun m => ⟨_, _, h γ Φ B s 𝓜 k g m hs hk hg hb⟩⟩

def auxDef_7485 (size : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := (aux_sym_7575 (size g) m + 1) * size g
def AuxNs917 (aux_sym_10288 : ℕ → ℕ) (size : ℕ → ℕ → ℕ) : Prop :=
  ∀ B : ℕ → ℕ, cardDef_25 B → AuxNs976 aux_sym_10288 fun g m => (B (size g m) + 1) * size g m
def auxDef_2156 (size : ℕ → ℕ) : Prop :=
  ∀ (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ), AuxNs976 aux_sym_10288 aux_sym_7575 → AuxNs1275 (aux_sym_10288 ∘ size) (auxDef_7485 size aux_sym_7575)
def auxDef_3226 (aux_sym_7170 : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ), AuxNs1275 aux_sym_10288 aux_sym_7575 → AuxNs625 aux_sym_7170 (aux_sym_10288 ∘ size) (auxDef_7485 size aux_sym_7575)
def auxDef_6075 (aux_sym_7170 : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ), AuxNs625 aux_sym_7170 aux_sym_10288 aux_sym_7575 → AuxNs3934 (aux_sym_10288 ∘ size) (auxDef_7485 size aux_sym_7575)

theorem aux_lem_20198 {B : ℕ → ℕ} {h_step_30897 : ℕ → ℕ → ℕ} {size₁ size₂ h_step_56196 : ℕ → ℕ} (hB : cardDef_25 B)
    (h₀ : AuxNs917 aux_sym_10288 h_step_30897) (h₁ : auxDef_2156 size₁) (h₂ : auxDef_3226 aux_sym_7170 size₂) (h₃ : auxDef_6075 aux_sym_7170 h_step_56196) :
    AuxNs3934 (((aux_sym_10288 ∘ size₁) ∘ size₂) ∘ h_step_56196) (auxDef_7485 h_step_56196 (auxDef_7485 size₂ (auxDef_7485 size₁
      fun g m => (B (h_step_30897 g m) + 1) * h_step_30897 g m))) :=
  h₃ _ _ (h₂ _ _ (h₁ _ _ (h₀ B hB)))

end aux_sym_5167.aux_sym_10678.AuxNs239
