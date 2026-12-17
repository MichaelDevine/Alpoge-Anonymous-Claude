import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation93
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq59
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

def aux_sym_5827 {C A : Type} [Inv A] (ζ : A) (u p q : C → A) : Option (Fin 4 × C) → A :=
  fun o => o.elim ζ fun i => ![u, fun c => (u c)⁻¹, p, q] i.1 i.2
theorem aux_lem_22924 {C A : Type} [Inv A] {ζ : A} {u p q : C → A} (P : A → Prop) (a : P ζ) (b : ∀ c, P (u c) ∧ P (u c)⁻¹)
    (c : ∀ c, P (p c)) (d : ∀ c, P (q c)) (i) : P (aux_sym_5827 ζ u p q i) := by
  rcases i with _ | ⟨i, e⟩
  · exact a
  · fin_cases i
    exacts [(b e).1, (b e).2, c e, d e]
theorem aux_eq_lem_12172 {C A B : Type} [Inv A] [Inv B] (f : A → B) (h : ∀ x, f x⁻¹ = (f x)⁻¹) (ζ : A) (u p q : C → A) :
    (fun i => f (aux_sym_5827 ζ u p q i)) = aux_sym_5827 (f ζ) (fun c => f (u c)) (fun c => f (p c)) fun c => f (q c) := by
  funext i
  rcases i with _ | ⟨i, e⟩
  · rfl
  · fin_cases i
    exacts [rfl, h _, rfl, rfl]

theorem aux_sym_5458.one' {k ν C : Type} [Field k] [Fintype C] [Nonempty C] {v : AbsoluteValue k ℝ} {ρ : ℕ} {row : ν → Fin ρ → k}
    {wt : ν → ℝ} {Q : Set ν} {b : ℝ} {r : Fin ρ → k} (h0 : 0 ≤ b) (h : ∃ j, j ∈ Q ∧ r = row j ∧ wt j ≤ b) :
    aux_sym_5458 v row wt Q C b r := by
  obtain ⟨j, a, rfl, c⟩ := h
  exact aux_sym_5458.aux_sym_62 (Classical.arbitrary C) a c h0

structure AuxStruct249 (S : AuxNs2700) (O C X : Type) where
  k₀ : Subfield S.G
  x : O → C → aux_sym_5734 S
  l : X → aux_sym_5734 S
  e : X → O → ℤ
  c₀ : O → C
  ζ : aux_sym_5734 S
  u : C → aux_sym_5734 S
  A : O → C → C → aux_sym_5734 S
  W : C → MvPolynomial (Option (Fin 4 × C)) ℚ
  aux_sym_8494 : ℕ → ValuationSubring ℂ → Prop
  w : ℕ → ℝ
  Rel : ∀ m, O → (C → S.k m) → (C → C → S.k m) → Prop
namespace AuxStruct249
variable {S : AuxNs2700} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] (D : AuxStruct249 S O C X)
abbrev aux_sym_1806 := Derivation D.k₀ S.G S.G
def gen : (O × C) ⊕ X → S.G := Sum.elim (fun p => aux_sym_8122 S (D.x p.1 p.2)) fun χ => aux_sym_8122 S (D.l χ)
def K : IntermediateField D.k₀ S.G := IntermediateField.adjoin D.k₀ (Set.range D.gen)
def aux_decl_322 (χ : X) (c : O → C) : aux_sym_5734 S := D.l χ * ∏ o, D.x o (c o) ^ D.e χ o
def aux_sym_1797 (δ : D.aux_sym_1806) (o : O) (b : C) : S.G := ∑ c, aux_sym_8122 S (D.A o b c) * δ (aux_sym_8122 S (D.x o c))
def aux_sym_852 (δ : D.aux_sym_1806) (o : O) (c : C) : S.G :=
  aeval (aux_sym_5827 (aux_sym_8122 S D.ζ) (fun e => aux_sym_8122 S (D.u e)) (D.aux_sym_1797 δ o) fun c' => aux_sym_8122 S (D.x o c' / D.x o c)) (D.W c)
def aux_decl_102 (δ : D.aux_sym_1806) (a : aux_sym_5734 S) : S.G := (aux_sym_8122 S a)⁻¹ * δ (aux_sym_8122 S a)
def aux_decl_181 (δ : D.aux_sym_1806) (χ : X) : S.G := δ (D.aux_decl_102 δ (D.l χ)) - ∑ o, D.e χ o * D.aux_sym_852 δ o (D.c₀ o)
structure AuxNs149 : Prop where
  o : ↑D.k₀ = S.o
  alg : ∀ x, IsAlgebraic D.k₀ (aux_sym_8122 S x) → aux_sym_8122 S x ∈ D.k₀
  aux_sym_7269 : ∀ a ∈ D.K, a ∈ S.AuxStruct4
  pos : ∃ j, D.gen j ∉ D.k₀
  one : ∀ o, D.x o (D.c₀ o) = 1
  nz : ∀ o c m m', D.x o c m ≠ 0 → D.x o c m' ≠ 0
  aux_sym_8229 : ∀ χ m, D.l χ m ≠ 0
  aux_sym_2745 : aux_sym_8122 S D.ζ ∈ D.k₀ ∧ ∀ c, aux_sym_8122 S (D.u c) ∈ D.k₀
  wt : (∀ m, @aux_sym_7418 (S.k m) (S.aux_sym_1319 m) (D.aux_sym_8494 m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0)
  aux_sym_7167 : ∃ 𝒟 : O → C → C → S.G, (∀ o c b, 𝒟 o c b ∈ D.K) ∧ ∀ (δ : D.aux_sym_1806) o c, δ (aux_sym_8122 S (D.x o c)) = ∑ b, 𝒟 o c b * D.aux_sym_1797 δ o b
  aux_sym_4350 : ∀ δ : D.aux_sym_1806, (∀ o b, δ (D.aux_sym_1797 δ o b) = 0) → ∀ o c, D.x o c 0 ≠ 0 →
    δ (D.aux_decl_102 δ (D.x o c)) = D.aux_sym_852 δ o c - D.aux_sym_852 δ o (D.c₀ o)
  aux_sym_5643 : ∀ (δ : D.aux_sym_1806) o (ω : C → aux_sym_5734 S) (d : C → C → aux_sym_5734 S), (∀ b, aux_sym_8122 S (ω b) = D.aux_sym_1797 δ o b) →
    (∀ c c', aux_sym_8122 S (d c c') = δ (aux_sym_8122 S (D.x o c' / D.x o c))) → ∀ᶠ m in (S.𝒰 : Filter ℕ), D.Rel m o (ω · m) fun c c' => d c c' m
  fld_1774 : ∃ n : ℕ, ∀ m (v : AbsoluteValue (S.k m) ℝ) E o c, AuxNs4682 v E → v 2⁻¹ ≤ E → (∀ e, v (D.u e m) ≤ E ∧ v (D.u e m)⁻¹ ≤ E) →
    D.x o c m ≠ 0 → (∀ c', v (D.x o c' m / D.x o c m) ≤ 1) → ∃ A : C → C → S.k m, (∀ b c', v (A b c') ≤ E ^ n) ∧
      ∀ ω d, D.Rel m o ω d → ∀ b, ω b = ∑ c', A b c' * d c c'
  tor : ∀ m (v : AbsoluteValue (S.k m) ℝ) (c : O → C) χ (V : ValuationSubring ℂ),
    (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → (∀ p : S.k m, (p : ℂ) ∈ V ↔ v p ≤ 1) →
      ¬ D.aux_sym_8494 m V → v (D.aux_decl_322 χ c m) = 1
abbrev aux_sym_4414 (O C X Φ : Type) := (O × C × C) ⊕ (X × (O → C)) ⊕ Φ
def aux_sym_425 {Φ : Type} (φ : Φ → aux_sym_5734 S) : aux_sym_4414 O C X Φ → aux_sym_5734 S :=
  Sum.elim (fun p => D.x p.1 p.2.2 / D.x p.1 p.2.1) (Sum.elim (fun p => D.aux_decl_322 p.1 p.2) φ)
def aux_sym_7833 {Φ k : Type} [Field k] {ρ : ℕ} (v : AbsoluteValue k ℝ) (ω : Fin ρ → O → C → k) (ξ : aux_sym_4414 O C X Φ → k)
    (d : Fin ρ → aux_sym_4414 O C X Φ → k) (c : O → C) (r : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧
  ((∃ o e, r = fun i => ω i o e) ∨ (∃ χ, r = fun i => (ξ (.inr (.inl (χ, c))))⁻¹ * d i (.inr (.inl (χ, c)))) ∨
    ∃ f, r = (fun i => d i (.inr (.inr f))) ∧ max 1 (v (ξ (.inr (.inr f)))) ^ 2 ≤ b)
variable {D}
omit [Fintype O] [Fintype C] [Fintype X] in
theorem aux_sym_5653 (δ : D.aux_sym_1806) {a : S.G} (h : a ∈ D.k₀) : δ a = 0 := δ.map_algebraMap ⟨a, h⟩
omit [Fintype O] [Fintype C] [Fintype X] in
theorem aux_sym_8893 (δ : D.aux_sym_1806) (e : ℤ) (a : S.G) : δ (e * a) = e * δ a := by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
omit [Fintype O] [Fintype C] [Fintype X] in
theorem aux_mem_lem_1669 (q : ℚ) : algebraMap ℚ S.G q ∈ D.k₀ := by
  rw [eq_ratCast]
  exact SubfieldClass.ratCast_mem _ q

theorem prod_eq_lem_76 (χ : X) (c : O → C) : aux_sym_8122 S (D.aux_decl_322 χ c) = aux_sym_8122 S (D.l χ) * ∏ o, aux_sym_8122 S (D.x o (c o)) ^ D.e χ o := by
  simp only [aux_decl_322, map_mul, map_prod, aux_eq_lem_15332]
theorem aux_lem_27281 (j) : D.gen j ∈ D.K := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
theorem aux_sym_10887 {Φ : Type} {φ : Φ → aux_sym_5734 S} (h : ∀ f, aux_sym_8122 S (φ f) ∈ D.K) (j) : aux_sym_8122 S (D.aux_sym_425 φ j) ∈ D.K := by
  rcases j with ⟨o, c, c'⟩ | ⟨χ, c⟩ | f
  · exact (aux_eq_lem_16217 _ _).symm ▸ div_mem (aux_lem_27281 (.inl (o, c'))) (aux_lem_27281 (.inl (o, c)))
  · exact (prod_eq_lem_76 χ c).symm ▸ mul_mem (aux_lem_27281 (.inr χ)) (prod_mem fun o _ => zpow_mem (aux_lem_27281 (.inl (o, c o))) _)
  · exact h f
theorem AuxNs149.aux_eq_lem_14812 (hD : D.AuxNs149) (χ : X) : D.aux_decl_322 χ D.c₀ = D.l χ := by simp [aux_decl_322, hD.one]
theorem AuxNs149.rep (hD : D.AuxNs149) {a : S.G} (h : a ∈ D.K) : ∃ z, aux_sym_8122 S z = a :=
  let ⟨z, _, e, _⟩ := hD.aux_sym_7269 a h
  ⟨z, e.symm⟩
theorem AuxNs149.sum_eq_lem_308 (hD : D.AuxNs149) (δ : D.aux_sym_1806) (χ : X) {c : O → C} (hc : ∀ o, D.x o (c o) 0 ≠ 0) :
    D.aux_decl_102 δ (D.aux_decl_322 χ c) = D.aux_decl_102 δ (D.l χ) + ∑ o, D.e χ o * D.aux_decl_102 δ (D.x o (c o)) := by
  simp only [aux_decl_102, prod_eq_lem_76]
  exact aux_sym_7139 δ _ _ _ (fun o => eventually_filter_iff_lem_5.2 (.of_forall fun m => hD.nz _ _ _ _ (hc o))) (eventually_filter_iff_lem_5.2 (.of_forall (hD.aux_sym_8229 χ)))
theorem AuxNs149.aux_lem_184 (hD : D.AuxNs149) {ρ : ℕ} (δ : Fin ρ → D.aux_sym_1806) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Φ : Type} {φ : Φ → aux_sym_5734 S}
    (h : ∀ f, aux_sym_8122 S (φ f) ∈ D.K) : ∃ (d : Fin ρ → aux_sym_4414 O C X Φ → aux_sym_5734 S) (ω : Fin ρ → O → C → aux_sym_5734 S),
      (∀ i j, aux_sym_8122 S (d i j) = δ i (aux_sym_8122 S (D.aux_sym_425 φ j))) ∧ ∀ i o b, aux_sym_8122 S (ω i o b) = D.aux_sym_1797 (δ i) o b := by
  choose d hd using fun i j => hD.rep (hK i _ (aux_sym_10887 h j))
  choose z hz using fun i (p : O × C) => hD.rep (hK i _ (aux_lem_27281 (.inl p)))
  exact ⟨d, fun i o b => ∑ c, D.A o b c * z i (o, c), hd, fun i o b => by
    simp only [map_sum, map_mul, hz]; rfl⟩

theorem AuxNs149.use (hD : D.AuxNs149) [Nonempty C] (h0 : auxDef_6) (h_step_41160 : intermediateFieldDerivationMatrixDef_3) {ρ : ℕ} (aux_sym_6778 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.aux_sym_1806) {Φ τ : Type} [Fintype Φ] [Fintype τ] {φ : Φ → aux_sym_5734 S} (hφ : ∀ f, aux_sym_8122 S (φ f) ∈ D.K)
    {d : Fin ρ → aux_sym_4414 O C X Φ → aux_sym_5734 S} {ω : Fin ρ → O → C → aux_sym_5734 S} (hd : ∀ i j, aux_sym_8122 S (d i j) = δ i (aux_sym_8122 S (D.aux_sym_425 φ j)))
    (hω : ∀ i o b, aux_sym_8122 S (ω i o b) = D.aux_sym_1797 (δ i) o b) (t : τ → aux_sym_5734 S) (ht : ∀ x, aux_sym_8122 S (t x) ∈ D.k₀) (a n : ℕ) (ha : 0 < a)
    (y y' : aux_sym_5734 S) (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (c : O → C) (E P : ℝ),
      (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → AuxNs4682 v E → (∀ x, v (t x m) ≤ E) →
      (∀ (r : Fin ρ → Fin ρ → S.k m) (b : Fin ρ → ℝ), (∀ j, aux_sym_7833 v (fun i o e => ω i o e m) (D.aux_sym_425 φ · m) (fun i j => d i j m) c (r j) (b j)) →
        v (Matrix.of r).det ≤ P * ∏ j, b j) → v (y m) ≤ E ^ n * P ^ a ∧ v (y' m) ≤ E ^ n * P ^ a) :
    aux_sym_8122 S y / aux_sym_8122 S y' ∈ D.k₀ := by
  classical
  obtain ⟨n₀, h2⟩ := hD.fld_1774
  have eK : IntermediateField.adjoin D.k₀ (Set.range fun j => aux_sym_8122 S (D.aux_sym_425 φ j)) = D.K :=
    le_antisymm (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact aux_sym_10887 hφ j))
      (IntermediateField.adjoin.mono _ _ _ (by
        rintro _ ⟨⟨o, c⟩ | χ, rfl⟩
        · exact ⟨.inl (o, D.c₀ o, c), congrArg (aux_sym_8122 S) ((congrArg (D.x o c / ·) (hD.one o)).trans (div_one _))⟩
        · exact ⟨.inr (.inl (χ, D.c₀)), congrArg (aux_sym_8122 S) (hD.aux_eq_lem_14812 χ)⟩))
  refine mem_of_intermediate_field_derivation_lem_9 h0 h_step_41160 D.k₀ hD.o a (n + (Fintype.card (Fin ρ → C) + n₀ * ρ) * a) ha (D.aux_sym_425 φ) δ d
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false)) D.aux_sym_8494 D.w (fun j => hD.aux_sym_7269 _ (aux_sym_10887 hφ j))
    (by rw [eK, aux_sym_6778]) (fun i j => (hd i j).symm) hD.wt.1 hD.wt.2 (Sum.elim t (aux_sym_5827 2⁻¹ D.u D.u D.u)) (by
      rintro (x | x)
      · exact ht x
      · exact aux_lem_22924 (fun z => aux_sym_8122 S z ∈ D.k₀) (by rw [aux_eq_lem_15406, map_ofNat]; exact inv_mem (ofNat_mem _ 2))
          (fun c => ⟨hD.aux_sym_2745.2 c, inv_mem (hD.aux_sym_2745.2 c)⟩) hD.aux_sym_2745.2 hD.aux_sym_2745.2 x) y y' ?_
  have h1 := eventually_all.2 fun i => eventually_all.2 fun o =>
    hD.aux_sym_5643 (δ i) o (ω i o) (fun c c' => d i (.inl (o, c, c'))) (hω i o) fun c c' => hd i _
  filter_upwards [h, h1] with m h h1
  clear eK hd hω ht aux_sym_6778
  refine ⟨h.1, fun v => ?_⟩
  choose c hc using fun o => Finite.exists_max fun c => v (D.x o c m)
  have hb : ∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1 := fun o => by
    have a1 : v 1 ≤ v (D.x o (c o) m) := (congrArg v (congrFun (hD.one o) m)).ge.trans (hc o _)
    rw [map_one] at a1
    exact ⟨v.pos_iff.1 (by linarith), fun c' => by rw [map_div₀]; exact div_le_one_of_le₀ (hc o c') (v.nonneg _)⟩
  refine ⟨{j | Sum.elim (fun p => p.2.1 = c p.1) (Sum.elim (fun p => p.2 = c) fun _ => True) j}, ?_,
    fun E R hE ht hR hM => ?_⟩
  · rintro (p | ⟨χ, c'⟩ | f) hj e
    · exact absurd e Bool.false_ne_true
    · obtain rfl : c' = c := hj
      refine ⟨?_, fun V => hD.tor m v _ χ V hb⟩
      change D.l χ m * (∏ o, D.x o (c' o) ^ D.e χ o) m ≠ 0
      rw [Finset.prod_apply]
      exact mul_ne_zero (hD.aux_sym_8229 χ m) (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (hb o).1)
    · exact absurd e Bool.false_ne_true
  have aux_sym_5432 : 1 ≤ E ^ n₀ := one_le_pow₀ hE.1
  have := h.2 v c E (E ^ (Fintype.card (Fin ρ → C) + n₀ * ρ) * R) hb hE (fun x => ht (.inl x)) fun r b hr => by
    have aux_sym_8407 : ∀ j, b j ≤ E ^ n₀ * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) aux_sym_5432
    have aux_sym_3389 : ∀ j, 0 ≤ E ^ n₀ * b j := fun j => (zero_le_one.trans (hr j).1).trans (aux_sym_8407 j)
    refine (matrix_det_le_lem_4 (C := C) hE hR (fun j => (aux_sym_1698 _ _ _ _).le) hM aux_sym_3389 fun j => ?_).trans (le_of_eq ?_)
    · obtain ⟨a1, ⟨o, e, a2⟩ | ⟨χ, a2⟩ | ⟨f, a2, a3⟩⟩ := hr j
      · obtain ⟨A, a3, aux_sym_6438⟩ := h2 m v E o (c o) hE (ht (.inr none))
          (fun e => ⟨ht (.inr (some (0, e))), ht (.inr (some (1, e)))⟩) (hb o).1 (hb o).2
        refine ⟨A e, fun c' => .inl (o, c o, c'), a2.trans (funext fun i => (aux_sym_6438 _ _ (h1 i o) e).trans ?_),
          fun c' => ⟨rfl, mul_le_mul (a3 e c') (le_trans ?_ a1) (aux_sym_1698 _ _ _ _).le (zero_le_one.trans aux_sym_5432)⟩⟩
        · rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) ((congrArg (· * _) inv_one).trans (one_mul _)).symm
        · exact le_of_eq ((congrArg (· ^ 2) (max_eq_left ((hb o).2 c'))).trans (one_pow 2))
      · exact aux_sym_5458.one' (aux_sym_3389 j) ⟨Sum.inr (Sum.inl (χ, c)), rfl, a2, a1.trans (aux_sym_8407 j)⟩
      · exact aux_sym_5458.one' (aux_sym_3389 j) ⟨Sum.inr (Sum.inr f), trivial,
          a2.trans (funext fun i => ((congrArg (· * _) inv_one).trans (one_mul _)).symm), a3.trans (aux_sym_8407 j)⟩
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      ring
  rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
end AuxStruct249

end aux_sym_2832.aux_sym_7288.aux_sym_2880
