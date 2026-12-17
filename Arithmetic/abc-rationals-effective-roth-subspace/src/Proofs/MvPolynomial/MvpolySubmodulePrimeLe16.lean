import Proofs.Finset.FinsetSumLe28
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomLe4
import Proofs.WittVector.WittMvpolyAlgHom5

section

noncomputable section
namespace aux_sym_4781.aux_sym_319
open scoped NNReal BigOperators
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (AuxStruct4 K dep)}
theorem aux_lem_27139 (h : x ≤ y) : submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_le_lem_7943 : submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y ≤ submoduleDef_45 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => aux_sym_3570 h h'

theorem aux_le_lem_4768 (h : S ≤ submoduleDef_45 p dep K ω x) (b : ℕ) : S ^ b ≤ submoduleDef_45 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using aux_mem_lem_1507 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans aux_le_lem_7943

theorem aux_le_lem_2701 (h : S ≤ submoduleDef_52 p dep K ω x) (b : ℕ) : S ^ b ≤ submoduleDef_52 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using aux_mem_lem_123 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => aux_mem_lem_766 h h')

theorem aux_le_lem_1739 (e f : ℕ) : (S * submoduleDef_45 p dep K ω x) ^ e * submoduleDef_45 p dep K ω y ^ f ≤
    S ^ e * submoduleDef_45 p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (aux_le_lem_4768 le_rfl e) (aux_le_lem_4768 le_rfl f)).trans aux_le_lem_7943)

theorem aux_le_lem_6291 {E b c : ℕ} (h : S ≤ submoduleDef_45 p dep K ω y) (h' : S' ≤ submoduleDef_45 p dep K ω y)
    (h'' : S'' ≤ submoduleDef_45 p dep K ω y)
    (z₁ : S ^ E * submoduleDef_45 p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * submoduleDef_45 p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * submoduleDef_45 p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * submoduleDef_45 p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (AuxStruct4 K dep)}, T ≤ submoduleDef_45 p dep K ω y →
      T * submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans aux_le_lem_7943
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (aux_le_lem_6332 (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((aux_le_lem_1739 _ _).trans z₃))
  refine (mul_le_mul' (aux_le_lem_6332 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((aux_le_lem_1739 _ _).trans z₁) ((aux_le_lem_1739 _ _).trans z₂)

end Degree
section h_step_5354
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n}
theorem aux_lem_6107 (j : ℕ) :
    aux_sym_5167.null p _ n k r τ γ U (j + 1) = aux_sym_5167.null p _ n k r τ γ U j ⊔
    submodulePrimeIInfDef p n k r τ γ U j :=
  rfl

theorem aux_le_lem_1782 (j : ℕ) : submodulePrimeIInfDef p n k r τ γ U j ≤ submoduleDef_45 p _ _ 1 k :=
  inf_le_left.trans inf_le_left

theorem aux_le_lem_5271 (j : ℕ) : aux_sym_5167.null p _ n k r τ γ U j ≤ submoduleDef_45 p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (aux_lem_6107 j).le.trans (sup_le ih (aux_le_lem_1782 j))

theorem finset_sum_le_of_submodule_lem (m : ℕ → ℕ)
    {Z : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submodulePrimeIInfDef p n k r τ γ U j ^ m j *
      submoduleDef_45 p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    aux_sym_5167.null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * submoduleDef_45 p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [aux_lem_6107]
    refine (mul_le_mul' (aux_le_lem_6332 (aux_le_lem_5271 i) (aux_le_lem_1782 i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk : ∀ (e : ℕ) (z : ℝ), submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k ^ e *
        submoduleDef_45 p _ _ 1 z ≤ submoduleDef_45 p _ _ 1 (e * k + z) :=
      fun e z => (mul_le_mul' (aux_le_lem_4768 le_rfl e) le_rfl).trans aux_le_lem_7943
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (aux_lem_27139 (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (aux_lem_27139 ?_))).trans (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith

end h_step_5354
section aux_sym_8238
variable {L V : Type} [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ)
    (y : V → L → ℤ)
def submoduleDef_35 (w : aux_sym_7815 (aux_sym_5167.AuxNs4792 L V)) : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) :=
  (aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y w).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype

variable {p dep N y}
theorem aux_iff_lem_1803 {w : aux_sym_7815 (aux_sym_5167.AuxNs4792 L V)} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep} : Q ∈
    submoduleDef_35 p dep N y w ↔
    ∃ h : Q ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N, (⟨Q, h⟩ : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N) ∈
        aux_sym_5167.aux_sym_10514.aux_sym_5434 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

theorem aux_lem_7178 (w w' : aux_sym_7815 (aux_sym_5167.AuxNs4792 L V)) : submoduleDef_35 p dep N y (w ⊓ w') =
    submoduleDef_35 p dep N y w ⊔ submoduleDef_35 p dep N y w' :=
  Submodule.map_sup _ _ _

theorem mem_of_list_lem_49 {w : aux_sym_7815 (aux_sym_5167.AuxNs4792 L V)} {l : List (aux_sym_7815 (aux_sym_5167.AuxNs4792 L V))}
    {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep}
    (h : Q ∈ submoduleDef_35 p dep N y w) (hl : ∀ x ∈ l, Q ∈ submoduleDef_35 p dep N y x) : Q ∈
        submoduleDef_35 p dep N y (.listDef_3 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := aux_iff_lem_1803.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := aux_iff_lem_1803.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact aux_iff_lem_1803.2 ⟨h₁, h₂, h₃⟩

end aux_sym_8238
end aux_sym_4781.aux_sym_319
