import Proofs.MvPolynomial.MvpolySubmodulePrime11

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

namespace AuxNs739

theorem aux_eq_lem_2401 {α : Type} (a b : aux_sym_7815 α) : aux_decl_877 (a ⊓ b) = aux_decl_877 a + aux_decl_877 b := rfl
theorem aux_eq_lem_8497 {α : Type} (a : α) : aux_decl_877 (aux_sym_7815.atom a) = 1 := rfl
theorem aux_iff_lem_170 {α : Type} (q : α → Prop) (a b : aux_sym_7815 α) : (a ⊓ b).AuxNs366 q ↔ a.AuxNs366 q ∧ b.AuxNs366 q := Iff.rfl

theorem sum_eq_lem_429 {α : Type} (x₀ : aux_sym_7815 α) : ∀ l : List (aux_sym_7815 α), aux_decl_877 (aux_sym_7815.listDef_3 x₀ l) = aux_decl_877 x₀ + (l.map aux_decl_877).sum
  | [] => by simp [aux_sym_7815.listDef_3]
  | a :: l => by
    have ih := sum_eq_lem_429 x₀ l
    simp only [aux_sym_7815.listDef_3] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_decl_877, ih]
    omega

theorem aux_lem_4021 {α : Type} {q : α → Prop} (x₀ : aux_sym_7815 α) (h₀ : x₀.AuxNs366 q) :
    ∀ l : List (aux_sym_7815 α), (∀ w ∈ l, w.AuxNs366 q) → (aux_sym_7815.listDef_3 x₀ l).AuxNs366 q
  | [], _ => by simpa [aux_sym_7815.listDef_3] using h₀
  | a :: l, h => by
    have ih := aux_lem_4021 x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [aux_sym_7815.listDef_3] at ih ⊢
    simp only [List.foldr_cons, aux_sym_7815.AuxNs366]
    exact ⟨h a (by simp), ih⟩

theorem aux_le_lem_217 {ι V : Type} (o : V) (r : AuxNs441 ι V) (c : ℕ) (h : ∀ f ∈ r.pl, aux_decl_877 f.P ≤ c) :
    aux_decl_877 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (AuxNs5604 ι V), (∀ f ∈ L, aux_decl_877 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ aux_sym_7815.atom (AuxNs4792.t o {f.ϖ} (f.g + r.θ))).map aux_decl_877).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, aux_eq_lem_2401, aux_eq_lem_8497]
      nlinarith
  unfold AuxNs441.K
  rw [sum_eq_lem_429, aux_eq_lem_8497]
  exact Nat.add_le_add_left (key r.pl h) 1

theorem aux_lem_22448 {ι V : Type} (o : V) (r : AuxNs441 ι V) (q : AuxNs4792 ι V → Prop) (hc : q (AuxNs4792.c r.ω r.γ))
    (aux_sym_7039 : ∀ f ∈ r.pl, f.P.AuxNs366 q ∧ q (AuxNs4792.t o {f.ϖ} (f.g + r.θ))) : (r.K o).AuxNs366 q := by
  unfold AuxNs441.K
  refine aux_lem_4021 (q := q) (aux_sym_7815.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (aux_iff_lem_170 q _ _).2 ⟨(aux_sym_7039 f hf).1, (aux_sym_7039 f hf).2⟩

section aux_sym_3465
variable {k s : ℕ}

private theorem aux_lt_lem_870 (hk : 1 ≤ k) : 0 < aux_sym_2158 k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold aux_sym_2158; positivity

theorem aux_le_lem_5188 (hk : 1 ≤ k) : aux_sym_2158 k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold aux_sym_2158
  rw [div_le_one (by positivity)]
  nlinarith

private theorem aux_le_lem_2995 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ aux_sym_6769 k s j := by
  have he := aux_lt_lem_870 hk
  unfold aux_sym_6769 aux_sym_5202
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

theorem aux_le_lem_9672 (hk : 1 ≤ k) (j : ℕ) : aux_sym_6769 k s j ≤ 1 := by
  have he0 := aux_lt_lem_870 hk
  have he1 := aux_le_lem_5188 hk
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold aux_sym_6769 aux_sym_5202
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ aux_sym_2158 k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : aux_sym_2158 k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (aux_sym_2158 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem aux_le_lem_3185 (hk : 1 ≤ k) : 0 ≤ auxDef_12410 k s := by
  unfold auxDef_12410
  exact div_nonneg (mul_nonneg (aux_le_lem_2995 hk 1) (aux_lt_lem_870 hk).le) (by positivity)

theorem aux_le_lem_738 (hk : 1 ≤ k) : auxDef_12410 k s ≤ 1 := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold auxDef_12410
  rw [div_le_one (by positivity)]
  have := mul_le_mul (aux_le_lem_9672 (s := s) hk 1) (aux_le_lem_5188 hk) (aux_lt_lem_870 hk).le zero_le_one
  nlinarith

theorem aux_le_lem_4217 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ auxDef_10970 k s j :=
  mul_nonneg (by positivity) (aux_le_lem_3185 hk)

theorem aux_le_lem_5184 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : auxDef_10970 k s j ≤ 1 + 2 * k := by
  unfold auxDef_10970
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := aux_le_lem_3185 (s := s) hk
  have h3 := aux_le_lem_738 (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - auxDef_12410 k s)]

theorem aux_le_lem_4609 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : auxDef_2222 k s j G ≤ k := by
  unfold auxDef_2222 aux_sym_2037
  have hc := aux_le_lem_9672 (s := s) hk j
  have hc' := aux_le_lem_2995 (s := s) hk (j - 1)
  have hθ := aux_le_lem_3185 (s := s) hk
  have h_step_41509 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h_step_36882 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg h_step_41509 (by linarith : (0 : ℝ) ≤ 2 * aux_sym_6769 k s (j - 1) + 4 * auxDef_12410 k s),
    mul_le_mul_of_nonneg_left hc h_step_41509]

theorem aux_le_lem_5198 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ auxDef_2407 k s j γ' := by
  unfold auxDef_2407
  have := mul_nonneg (aux_le_lem_2995 (s := s) hk j) hγ
  have := aux_le_lem_4217 (s := s) hk j
  have := aux_le_lem_3185 (s := s) hk
  linarith

theorem aux_le_lem_2490 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    auxDef_2407 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold auxDef_2407
  have := mul_le_mul (aux_le_lem_9672 (s := s) hk j) hγ' hγ zero_le_one
  have := aux_le_lem_5184 hk hs j
  have := aux_le_lem_738 (s := s) hk
  linarith

theorem aux_le_lem_9761 (h_step_11541 : logDef_131) (hk : 1 ≤ k) (hs : s ≤ k) : k ^ 2 + 2 * k + 2 ≤ aux_sym_5464 k := by
  have := (h_step_11541 k s hk hs).2.2.2.2.2.1
  nlinarith

theorem aux_le_lem_8251 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith

end aux_sym_3465


section aux_sym_2772
variable {ι V : Type}
theorem aux_sym_7493 (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (AuxNs4792.t z T θ : AuxNs4792 ι V).AuxNs149 R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem iff_of_nnreal_lem_4 (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (AuxNs4792.c ω γ : AuxNs4792 ι V).AuxNs149 R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem iff_of_finset_lem_24 (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (AuxNs4792.t z T θ : AuxNs4792 ι V).AuxStruct101 A ↔ z ∈ A := Iff.rfl
theorem of_nnreal_lem_324 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (AuxNs4792.c ω γ : AuxNs4792 ι V).AuxStruct101 A := trivial
end aux_sym_2772

section listDef_82
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def auxDef_2900 (ι : Type) (s B : ℕ) : Set (aux_sym_10993 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}

def AuxStruct77 (ι κ φ : Type) (s B k : ℕ) (a : AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s B)) : Prop :=
  a.AuxNs149 (aux_sym_5464 k) ∧ a.AuxStruct101 (auxDef_2900 ι s B)

theorem aux_mem_lem_2567 (B : ℕ) : (Sum.inl () : aux_sym_10993 ι s B) ∈ auxDef_2900 ι s B := by simp [auxDef_2900]
theorem aux_mem_lem_68 (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : aux_sym_10993 ι s B) ∈ auxDef_2900 ι s B := by simp [auxDef_2900]

theorem aux_mem_lem_194 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : aux_sym_6157 ι κ φ s) ∈ aux_sym_6772 κ i := by
  simp [aux_sym_6772]
theorem aux_mem_lem_134 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : aux_sym_6157 ι κ φ s) ∈ aux_sym_7994 κ := by
  simp [aux_sym_7994]

theorem aux_le_lem_1565 (hR : 3 ≤ aux_sym_5464 k) (x : AuxStruct7 ι φ s k) (l : ι) :
    2 / (aux_sym_5464 k : ℝ) ≤ (nnrealDef_175 x l : ℝ) ∧ (nnrealDef_175 x l : ℝ) ≤ 1 - 1 / (aux_sym_5464 k : ℝ) := by
  have aux_sym_6589 : (x.1 l : ℕ) < aux_sym_5464 k := (x.1 l).isLt
  have aux_sym_3668 : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ aux_sym_5464 k := by
    have : max 2 (x.1 l : ℕ) ≤ aux_sym_5464 k - 1 := max_le (by omega) (by omega)
    omega
  have e : (nnrealDef_175 x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (aux_sym_5464 k : ℝ) := by
    rw [nnrealDef_175, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have h_step_12408 : (0 : ℝ) < aux_sym_5464 k := by exact_mod_cast (show 0 < aux_sym_5464 k by omega)
  have h_step_53307 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast aux_sym_3668
  have h_step_37784 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ aux_sym_5464 k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right h_step_53307 h_step_12408.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one h_step_12408]
  exact h_step_37784

theorem aux_sym_1927 (x : AuxStruct7 ι φ s k) (l : aux_sym_6157 ι κ φ s) : (∃ l', auxDef_709 x l = nnrealDef_175 x l') ∨ auxDef_709 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

theorem aux_le_lem_3375 (hR : 3 ≤ aux_sym_5464 k) (x : AuxStruct7 ι φ s k) (l : aux_sym_6157 ι κ φ s) :
    2 / (aux_sym_5464 k : ℝ) ≤ (auxDef_709 x l : ℝ) ∧ (auxDef_709 x l : ℝ) ≤ 1 := by
  have h_step_12408 : (0 : ℝ) < aux_sym_5464 k := by exact_mod_cast (show 0 < aux_sym_5464 k by omega)
  have h_step_49090 : (3 : ℝ) ≤ aux_sym_5464 k := by exact_mod_cast hR
  rcases aux_sym_1927 x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := aux_le_lem_1565 hR x l'
    have hp : 0 ≤ 1 / (aux_sym_5464 k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one h_step_12408]; linarith, le_rfl⟩

private theorem aux_le_lem_4155 (hR : 3 ≤ aux_sym_5464 k) (x : AuxStruct7 ι φ s k) (l : aux_sym_6157 ι κ φ s) : auxDef_709 x l ≤ 1 := by
  have := (aux_le_lem_3375 hR x l).2
  exact_mod_cast this

theorem aux_le_lem_5456 (hk : 1 ≤ k) (x : AuxStruct7 ι φ s k) (i : Fin s) : 0 ≤ auxDef_7742 x i ∧ auxDef_7742 x i ≤ (k : ℝ) ^ 2 := by
  have h_step_12408 : (0 : ℝ) < aux_sym_5464 k := by exact_mod_cast (show 0 < aux_sym_5464 k from Nat.one_le_two_pow)
  have aux_sym_6589 : (x.2.1 i : ℕ) ≤ k * k * aux_sym_5464 k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have h_step_714 : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * aux_sym_5464 k := by
    rw [sq]; exact_mod_cast aux_sym_6589
  unfold auxDef_7742
  exact ⟨by positivity, by rw [div_le_iff₀ h_step_12408]; exact h_step_714⟩


theorem card_eq_lem_59 (i : Fin s) :
    aux_decl_877 (aux_decl_973 κ n i : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))) = 1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))),
      (∀ b, aux_decl_877 (f b) = 1) → ((L.map f).map aux_decl_877).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold aux_decl_973
  rw [sum_eq_lem_429, aux_eq_lem_8497, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem aux_lem_17738 (x : AuxStruct7 ι φ s k) (i : Fin s) (P : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))))
    {f : AuxNs5604 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))} (hf : f ∈ (finsetDef_355 κ n x i P).pl) :
    f.P = P ⊓ aux_decl_973 κ n i ⊓ aux_sym_5747 κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = auxDef_2222 k s j (x.2.2.1 i f') := by
  simp only [finsetDef_355, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

theorem le_of_card_lem_21 (hφ : Fintype.card φ ≤ k) (x : AuxStruct7 ι φ s k) (i : Fin s)
    (P : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))) : (finsetDef_355 κ n x i P).pl.length ≤ k := by
  simp only [finsetDef_355, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

theorem card_le_lem_278 (hφ : Fintype.card φ ≤ k) (x : AuxStruct7 ι φ s k) (i : Fin s)
    (P : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))) :
    aux_decl_877 ((finsetDef_355 κ n x i P).K (.inl ())) ≤ 1 + k * (aux_decl_877 P + (1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := aux_le_lem_217 (Sum.inl ()) (finsetDef_355 κ n x i P) (aux_decl_877 P + (1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(aux_lem_17738 x i P hf).1, aux_eq_lem_2401, aux_eq_lem_2401, card_eq_lem_59]; exact le_rfl)
  have hl := le_of_card_lem_21 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem aux_lt_lem_693 (x : AuxStruct7 ι φ s k) (j : ℕ) : auxDef_7199 κ n x (j + 1) =
    if h : j < s then auxDef_7199 κ n x j ⊓ aux_sym_1660 κ n x ⟨j, h⟩ else auxDef_7199 κ n x j := rfl

theorem card_le_lem_369 (hφ : Fintype.card φ ≤ k) (x : AuxStruct7 ι φ s k) : ∀ j : ℕ,
    aux_decl_877 (auxDef_7199 κ n x j) + (1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := card_le_lem_369 hφ x j
    rw [aux_lt_lem_693]
    split_ifs with h
    · rw [aux_eq_lem_2401]
      have hK : aux_decl_877 (aux_sym_1660 κ n x ⟨j, h⟩) ≤
          1 + k * (aux_decl_877 (auxDef_7199 κ n x j) + (1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 2) :=
        card_le_lem_278 hφ x ⟨j, h⟩ (auxDef_7199 κ n x j)
      calc aux_decl_877 (auxDef_7199 κ n x j) + aux_decl_877 (aux_sym_1660 κ n x ⟨j, h⟩) + (1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (aux_decl_877 (auxDef_7199 κ n x j) + (1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 3) := aux_le_lem_8251 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem finset_sum_lt_lem_12 (x : AuxStruct7 ι φ s k) : ∀ j : ℕ, aux_decl_877 (auxDef_7199 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then aux_decl_877 (aux_sym_1660 κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, aux_lt_lem_693]
    split_ifs with h
    · rw [aux_eq_lem_2401, finset_sum_lt_lem_12 x j]; omega
    · rw [finset_sum_lt_lem_12 x j]; omega

theorem aux_lem_23 (h_step_11541 : logDef_131) (hk : 1 ≤ k) (hs : s ≤ k) (hι : Fintype.card ι ≤ k) (hφ : Fintype.card φ ≤ k)
    (hnk : n ≤ k) (x : AuxStruct7 ι φ s k) : ((List.finRange s).map fun i => aux_decl_877 (aux_sym_1660 κ n x i)).sum ≤ aux_sym_5464 k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, aux_decl_877 (aux_sym_1660 κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then aux_decl_877 (aux_sym_1660 κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then aux_decl_877 (aux_sym_1660 κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := finset_sum_lt_lem_12 (κ := κ) (n := n) x s
  have h3 := card_le_lem_369 (κ := κ) (n := n) hφ x s
  have hB := ((h_step_11541 k s hk hs).2.2.2.2.1 (Fintype.card ι) n hι hnk).2.2
  have h4 : (k + 2) ^ s ≤ (k + 2) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι ≤ (aux_sym_9892 (Fintype.card ι) n k s + 2) ^ k :=
    (Nat.pow_le_pow_left (by unfold aux_sym_1120; omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have aux_sym_10106 : (k + 2) ^ s * ((1 + (aux_sym_1120 ι n s k + 1) ^ Fintype.card ι) + 4) ≤
      (k + 2) ^ (2 * k + 2) * ((aux_sym_9892 (Fintype.card ι) n k s + 2) ^ k + 8) :=
    Nat.mul_le_mul h4 (by omega)
  omega

section aux_sym_1573
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ aux_sym_5464 k) (h_step_49090 : 3 ≤ aux_sym_5464 k)
include hk hR

theorem aux_lem_18863 : (aux_sym_5747 κ n : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))).AuxNs366 (AuxStruct77 ι κ φ s (aux_sym_1120 ι n s k) k) :=
  ⟨(aux_sym_7493 _ _ _ _).2 ⟨⟨_, aux_mem_lem_134⟩, aux_le_lem_3185 hk, by nlinarith [aux_le_lem_738 (s := s) hk]⟩, aux_mem_lem_2567 _⟩

theorem aux_lem_7646 (i : Fin s) :
    (aux_decl_973 κ n i : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))).AuxNs366 (AuxStruct77 ι κ φ s (aux_sym_1120 ι n s k) k) := by
  have h0 := aux_le_lem_3185 (s := s) hk
  have h1 := aux_le_lem_738 (s := s) hk
  unfold aux_decl_973
  refine aux_lem_4021 (q := AuxStruct77 ι κ φ s (aux_sym_1120 ι n s k) k) _ ?_ _ ?_
  · exact ⟨(aux_sym_7493 _ _ _ _).2 ⟨⟨_, aux_mem_lem_194 i⟩, by linarith, by nlinarith⟩, aux_mem_lem_68 _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(aux_sym_7493 _ _ _ _).2 ⟨⟨_, aux_mem_lem_194 i⟩, by linarith, by nlinarith⟩, aux_mem_lem_68 _ i _⟩

include hs h_step_49090 in
theorem aux_lem_16216 (x : AuxStruct7 ι φ s k) (i : Fin s) (P : aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k))))
    (hP : P.AuxNs366 (AuxStruct77 ι κ φ s (aux_sym_1120 ι n s k) k)) :
    ((finsetDef_355 κ n x i P).K (.inl ())).AuxNs366 (AuxStruct77 ι κ φ s (aux_sym_1120 ι n s k) k) := by
  have h0 := aux_le_lem_3185 (s := s) hk
  have h1 := aux_le_lem_738 (s := s) hk
  have hg := aux_le_lem_5456 hk x i
  apply aux_lem_22448
  · refine ⟨(iff_of_nnreal_lem_4 _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, of_nnreal_lem_324 _ _ _⟩
    · show nnrealDef_227 κ x i l ≤ 1
      unfold nnrealDef_227
      split_ifs
      exacts [aux_le_lem_4155 h_step_49090 x l, zero_le_one]
    · show 1 / 2 ≤ nnrealDef_227 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold nnrealDef_227
      rw [if_pos (aux_mem_lem_194 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact aux_le_lem_5198 hk _ hg.1
    · exact (aux_le_lem_2490 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := aux_lem_17738 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, aux_lem_7646 hk hR i⟩, aux_lem_18863 hk hR⟩
    · have hG := aux_le_lem_4609 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(aux_sym_7493 _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, aux_mem_lem_2567 _⟩
      · show 0 ≤ f.g + auxDef_12410 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + auxDef_12410 k s ≤ _
        rw [hgf]
        nlinarith

include hs h_step_49090 in
theorem aux_lem_5218 (x : AuxStruct7 ι φ s k) : ∀ j : ℕ, (auxDef_7199 κ n x j).AuxNs366 (AuxStruct77 ι κ φ s (aux_sym_1120 ι n s k) k)
  | 0 => aux_lem_18863 hk hR
  | j + 1 => by
    rw [aux_lt_lem_693]
    split_ifs with h
    · exact (aux_iff_lem_170 _ _ _).2 ⟨aux_lem_5218 x j, aux_lem_16216 hk hs hR h_step_49090 x ⟨j, h⟩ _ (aux_lem_5218 x j)⟩
    · exact aux_lem_5218 x j
end aux_sym_1573

end listDef_82

end AuxNs739

theorem aux_lem_1944 (h_step_11541 : logDef_131) : cardDef_119 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  have hk : 1 ≤ k := by omega
  have hE := (h_step_11541 k s hk hs).2.2.2.2.2.1
  have hR : k ^ 2 + 2 * k + 2 ≤ aux_sym_5464 k := by nlinarith
  have h_step_49090 : 3 ≤ aux_sym_5464 k := by nlinarith
  have h_step_33797 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ aux_sym_5464 k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ aux_sym_5464 k by omega), (show 0 < aux_sym_5464 k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (aux_sym_6157 ι κ φ s) ≤ aux_sym_5464 k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < aux_sym_2524 ι κ φ n s l ∧ aux_sym_2524 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((aux_sym_5464 k : ℕ) : ℝ) ≤ (auxDef_709 x l : ℝ) ∧ (auxDef_709 x l : ℝ) ≤ 2 - 1 / ((aux_sym_5464 k : ℕ) : ℝ)
    have h := AuxNs739.aux_le_lem_3375 h_step_49090 x l
    have h_step_12408 : (1 : ℝ) ≤ aux_sym_5464 k := by exact_mod_cast (show 1 ≤ aux_sym_5464 k by omega)
    have : 1 / ((aux_sym_5464 k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h_step_12408
    exact ⟨h.1, by linarith [h.2]⟩
  · exact AuxNs739.aux_mem_lem_2567 _
  · show (((List.finRange s).map fun i => finsetDef_355 κ n x i (auxDef_7199 κ n x i)).map
      fun r => aux_decl_877 (r.K (Sum.inl ()))).sum ≤ aux_sym_5464 k
    rw [List.map_map]
    exact AuxNs739.aux_lem_23 h_step_11541 hk hs hι hφ hnk x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, AuxNs739.aux_lem_16216 hk hs h_step_33797 h_step_49090 x i _ (AuxNs739.aux_lem_5218 hk hs h_step_33797 h_step_49090 x i), ?_⟩
    · show AuxNs4792.AuxNs149 (aux_sym_5464 k) (AuxNs4792.t (Sum.inr (Sum.inl i) : aux_sym_10993 ι s (aux_sym_1120 ι n s k)) (aux_sym_6772 κ i) (auxDef_12410 k s))
      exact (AuxNs739.aux_sym_7493 _ _ _ _).2 ⟨⟨_, AuxNs739.aux_mem_lem_194 i⟩, AuxNs739.aux_le_lem_3185 hk,
        by nlinarith [AuxNs739.aux_le_lem_738 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := AuxNs739.aux_lem_17738 x i _ hf
      refine ⟨?_, ?_⟩
      · show aux_sym_2524 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end aux_sym_5167.aux_sym_10514
