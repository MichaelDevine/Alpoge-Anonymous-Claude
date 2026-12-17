import Proofs.MvPolynomial.MvpolyAlgHomPrime3
import Proofs.Submodule.SubmoduleLinearMapFinsetLe
import Proofs.WittVector.WittMvpolyAlgHom12

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

namespace AuxNs4199

section AuxNs6552
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (AuxStruct4 K dep)}

theorem aux_le_lem_3160 (h : x ≤ y) : submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω y :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h
theorem aux_le_lem_1800 : submoduleDef_45 p dep K ω x * submoduleDef_45 p dep K ω y ≤ submoduleDef_45 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => aux_sym_3570 h h'
theorem aux_le_lem_1741 (h : S ≤ submoduleDef_45 p dep K ω x) (b : ℕ) : S ^ b ≤ submoduleDef_45 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using aux_mem_lem_1507 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans aux_le_lem_1800
theorem aux_le_lem_8109 (h : S ≤ submoduleDef_52 p dep K ω x) (b : ℕ) : S ^ b ≤ submoduleDef_52 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using aux_mem_lem_123 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => aux_mem_lem_766 h h')

theorem aux_sym_2433 (e f : ℕ) : (S * submoduleDef_45 p dep K ω x) ^ e * submoduleDef_45 p dep K ω y ^ f ≤ S ^ e * submoduleDef_45 p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (aux_le_lem_1741 le_rfl e) (aux_le_lem_1741 le_rfl f)).trans aux_le_lem_1800)

theorem aux_decl_412 {E b c : ℕ} (h : S ≤ submoduleDef_45 p dep K ω y) (h' : S' ≤ submoduleDef_45 p dep K ω y) (h'' : S'' ≤ submoduleDef_45 p dep K ω y)
    (z₁ : S ^ E * submoduleDef_45 p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * submoduleDef_45 p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * submoduleDef_45 p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * submoduleDef_45 p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (AuxStruct4 K dep)}, T ≤ submoduleDef_45 p dep K ω y → T * submoduleDef_45 p dep K ω x ≤ submoduleDef_45 p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans aux_le_lem_1800
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (aux_le_lem_10339 (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((aux_sym_2433 _ _).trans z₃))
  refine (mul_le_mul' (aux_le_lem_10339 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((aux_sym_2433 _ _).trans z₁) ((aux_sym_2433 _ _).trans z₂)
end AuxNs6552

section AuxNs3220
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n}

theorem aux_lem_6107 (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ submodulePrimeIInfDef_2 p n k r τ γ U j := rfl
theorem aux_le_lem_3788 (j : ℕ) : submodulePrimeIInfDef_2 p n k r τ γ U j ≤ submoduleDef_45 p _ _ 1 k := inf_le_left.trans inf_le_left
theorem aux_le_lem_5109 (j : ℕ) : null p _ n k r τ γ U j ≤ submoduleDef_45 p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [aux_lem_6107]; exact sup_le ih (aux_le_lem_3788 j)

theorem finset_sum_le_of_submodule_lem_2 (m : ℕ → ℕ) {Z : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submodulePrimeIInfDef_2 p n k r τ γ U j ^ m j *
      submoduleDef_45 p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * submoduleDef_45 p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [aux_lem_6107]
    refine (mul_le_mul' (aux_le_lem_10339 (aux_le_lem_5109 i) (aux_le_lem_3788 i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (aux_le_lem_1741 le_rfl _) le_rfl).trans aux_le_lem_1800)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (aux_le_lem_3160 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (aux_le_lem_1741 le_rfl _) le_rfl).trans aux_le_lem_1800).trans
        (aux_le_lem_3160 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end AuxNs3220

section aux_sym_8238
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)

def aux_sym_7019 (w : aux_sym_7815 (AuxNs4792 L V)) : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) :=
  (aux_sym_5434 p dep N y w).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype
variable {p dep N y}
theorem aux_iff_lem_959 {w : aux_sym_7815 (AuxNs4792 L V)} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep} : Q ∈ aux_sym_7019 p dep N y w ↔
    ∃ h : Q ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N, (⟨Q, h⟩ : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N) ∈ aux_sym_5434 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
theorem aux_eq_lem_7586 (w w' : aux_sym_7815 (AuxNs4792 L V)) : aux_sym_7019 p dep N y (w ⊓ w') = aux_sym_7019 p dep N y w ⊔ aux_sym_7019 p dep N y w' :=
  Submodule.map_sup _ _ _
theorem mem_of_list_lem_19 {w : aux_sym_7815 (AuxNs4792 L V)} {l : List (aux_sym_7815 (AuxNs4792 L V))} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep}
    (h : Q ∈ aux_sym_7019 p dep N y w) (hl : ∀ x ∈ l, Q ∈ aux_sym_7019 p dep N y x) : Q ∈ aux_sym_7019 p dep N y (.listDef_3 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := aux_iff_lem_959.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := aux_iff_lem_959.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact aux_iff_lem_959.2 ⟨h1, h2, h3⟩
end aux_sym_8238

section h_step_44765
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem aux_iff_lem_104 {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n} {x : ℝ} :
    aux_sym_240 (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDef_45 p (aux_sym_2524 ι κ φ n s) _ 1 x ↔ Q ∈ submoduleDef_45 p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = aux_sym_2524 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => aux_sym_6919.2 fun a ha => ?_, fun hQ => AuxNs2270.aux_mem_lem_1915 h (ω := 1) hQ⟩
  have inj : Function.Injective (auxDef_7101 (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : aux_sym_6157 ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (auxDef_7101 (κ := κ) (φ := φ) (s := s) n v).1.2 = (auxDef_7101 (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := aux_sym_6919.1 hQ (Finsupp.mapDomain (auxDef_7101 n) a) (by
    rw [aux_sym_240, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (AuxNs2270.aux_eq_lem_12973 h 1 a).symm.trans_le this

theorem aux_le_lem_9069 {i j : Fin s} (h : j ≤ i) (l : aux_sym_6157 ι κ φ s) : aux_sym_5845 (aux_sym_6772 κ j) l ≤ aux_sym_5845 (aux_sym_6772 κ i) l := by
  have sub : l ∈ aux_sym_6772 (ι := ι) (φ := φ) κ j → l ∈ aux_sym_6772 (ι := ι) (φ := φ) κ i := by
    simp only [aux_sym_6772, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold aux_sym_5845
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem aux_le_lem_6282 {N : ℝ} {y : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ} (x : AuxStruct7 ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : aux_sym_7019 p (aux_sym_2524 ι κ φ n s) N y (aux_sym_1660 κ n x j) ≤ aux_sym_7019 p (aux_sym_2524 ι κ φ n s) N y (auxDef_7199 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [auxDef_7199, dif_pos j.2, aux_eq_lem_7586]
    exact le_sup_right
  | succ i _ ih =>
    rw [auxDef_7199]
    split_ifs
    · rw [aux_eq_lem_7586]
      exact le_sup_of_le_left ih
    · exact ih
end h_step_44765

end AuxNs4199
end aux_sym_5167.aux_sym_10514
