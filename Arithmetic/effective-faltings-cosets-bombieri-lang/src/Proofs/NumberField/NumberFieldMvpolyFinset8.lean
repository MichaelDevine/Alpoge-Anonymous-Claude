module
public import Proofs.MvPolynomial.MvpolyFinsetCard20
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom37
public import Proofs.NumberField.NumberFieldMvpolyCard8
public import Proofs.NumberField.NumberFieldMvpolyFinrank69
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs961
open NumberField MvPolynomial AuxNs2655

section Sized
variable {k : Type} [Field k] {n : ℕ} {θ : k}

private theorem aux_lem_20031 {a b : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : AuxNs302 a θ p) (hab : a ≤ b) :
    AuxNs302 b θ p := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a b q q).1 hab hq, rfl⟩

private theorem mvpoly_lem_165 (θ : k) (j : Fin (n + 1)) : AuxNs302 1 θ (X j : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, -, hX, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (Option (Fin (n + 1))) (Option (Fin (n + 1))) 1 1 0 0
  exact ⟨X (some j), hX _, by simp [AuxNs4389.aux_sym_9076]⟩

private theorem aux_lem_10176 (a : ℕ) : AuxNs302 a θ (0 : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, h0, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a a 0 0
  exact ⟨0, h0, by simp [AuxNs4389.aux_sym_9076]⟩

private theorem of_mvpoly_lem_353 {a b : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : AuxNs302 a θ p) (h' : AuxNs302 b θ p') :
    AuxNs302 (a + b) θ (p * p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, -, hm, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ (Option (Fin (n + 1))) a b q q'
  exact ⟨q * q', hm hq hq', by simp [AuxNs4389.aux_sym_9076]⟩

private theorem of_mvpoly_lem_52 {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : AuxNs302 a θ p) (e : ℕ) :
    AuxNs302 (e * a) θ (p ^ e) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ (Option (Fin (n + 1))) a a q q
  exact ⟨q ^ e, hp hq e, by simp [AuxNs4389.aux_sym_9076]⟩

private theorem of_mvpoly_lem_320 {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : AuxNs302 a θ p) : AuxNs302 a θ (-p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, hn, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ (Option (Fin (n + 1))) a a q q
  exact ⟨-q, hn hq, by simp [AuxNs4389.aux_sym_9076]⟩

private theorem of_mvpoly_lem_207 {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : AuxNs302 a θ p) (h' : AuxNs302 a θ p') :
    AuxNs302 (a + 1) θ (p + p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, ha, -⟩ := aux_sym_5167.V.aux_sym_7037.aux_lem_31905 _ (Option (Fin (n + 1))) a a q q'
  exact ⟨q + q', ha hq hq', by simp [AuxNs4389.aux_sym_9076]⟩

private theorem of_mvpoly_lem_55 {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : AuxNs302 a θ p) (h' : AuxNs302 a θ p') :
    AuxNs302 (a + 1) θ (p - p') := by
  rw [sub_eq_add_neg]
  exact of_mvpoly_lem_207 h (of_mvpoly_lem_320 h')

private theorem card_sum_of_mvpoly_lem {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, AuxNs302 a θ (f i)) : AuxNs302 (a + Fintype.card β) θ (∑ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∑ i, q i, (hs Finset.univ q fun i _ => hq i).1, ?_⟩
  simp only [AuxNs4389.aux_sym_9076] at hqs ⊢
  simp [hqs]

private theorem card_prod_of_mvpoly_lem {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, AuxNs302 a θ (f i)) : AuxNs302 (Fintype.card β * a) θ (∏ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∏ i, q i, (hs Finset.univ q fun i _ => hq i).2, ?_⟩
  simp only [AuxNs4389.aux_sym_9076] at hqs ⊢
  simp [hqs]

private theorem option_eq_of_mvpoly_lem {m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (q : MvPolynomial (Option (Fin (n + 1))) ℤ) :
    AuxNs4389.aux_sym_9076 θ (rename (Option.map f) q) = rename f (AuxNs4389.aux_sym_9076 θ q) := by
  simp only [AuxNs4389.aux_sym_9076]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => rcases o with _ | j <;> simp [hp]

private theorem aux_sym_10035 {m a : ℕ} (f : Fin (n + 1) → Fin (m + 1)) {p : MvPolynomial (Fin (n + 1)) k}
    (h : AuxNs302 a θ p) : AuxNs302 a θ (rename f p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hr, -⟩ :=
    aux_sym_5167.V.aux_sym_7037.aux_lem_31905 (Option (Fin (n + 1))) (Option (Fin (m + 1))) a a q q
  exact ⟨rename (Option.map f) q, hr hq _, option_eq_of_mvpoly_lem f q⟩

end Sized

private theorem aux_le_lem_5949 {r g : ℕ} {F : Type} [CommSemiring F] {p : MvPolynomial (Fin (r + 1)) F}
    (hp : p.totalDegree ≤ g) {α : Fin (r + 1) →₀ ℕ} (hα : α ∈ p.support) (m : Fin (r + 1)) : α m ≤ g := by
  refine le_trans ?_ ((le_totalDegree hα).trans hp)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

private theorem aux_le_lem_8643 {r g : ℕ} {F : Type} [CommSemiring F] (p : MvPolynomial (Fin (r + 1)) F)
    (hp : p.totalDegree ≤ g) : p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ m, α m ≤ g := fun α hα m => aux_le_lem_5949 hp hα m
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α m => ⟨min (α m) g, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        ext m
        have := congrFun hab m
        simp only [Fin.mk.injEq, min_eq_left (hle a ha m), min_eq_left (hle b hb m)] at this
        exact this
    _ = (g + 1) ^ (r + 1) := by simp

variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

private theorem card_le_of_mvpoly_lem_2 {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (hr : r + 1 ≤ g) (aux_sym_8921 : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (auxDef_35 σ) ≤ g * (g + 1) ^ g := by
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)
      ≤ ∑ _i : ι', (g + 1) ^ g := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_coe]
        exact (Finset.card_filter_le _ _).trans ((aux_le_lem_8643 _ (aux_sym_8921 i)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) hr))
    _ ≤ g * (g + 1) ^ g := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard

private theorem aux_lem_29971 {g T : ℕ} (hg : 1 ≤ g) (hT : T ≤ g * (g + 1) ^ g) :
    ∃ Q, g ≤ Q ∧ T ≤ Q ∧ (g + 1) ^ g ≤ Q ∧ 1 ≤ Q ∧ 34 * Q ^ 4 ≤ aux_sym_8316 g := by
  have hP : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨(g + 2) ^ (g + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · exact Nat.one_le_pow _ _ (by omega)
  · have aux_sym_4030 : 34 ≤ (g + 2) ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 12)
    have : aux_sym_8316 g = (g + 2) ^ 12 * ((g + 2) ^ (g + 1)) ^ 4 := by
      unfold aux_sym_8316; rw [← pow_mul, ← pow_add]; ring_nf
    rw [this]
    exact Nat.mul_le_mul_right _ aux_sym_4030

theorem card_le_lem_309 {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g) (hr : r + 1 ≤ g)
    (aux_sym_8921 : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (auxDef_35 σ) ≤ aux_sym_8316 g := by
  obtain ⟨Q, -, hT, -, hQ, h⟩ := aux_lem_29971 (by omega) (card_le_of_mvpoly_lem_2 hcard hr aux_sym_8921)
  nlinarith [Nat.one_le_pow 4 Q hQ, pow_le_pow_left₀ (Nat.zero_le _) hQ 3]

theorem of_number_field_mvpoly_lem_2 [NumberField k] {g : ℕ} {θ : k} [Fintype ι] {ω : AuxNs3590 ρ} (h : AuxNs4373 g θ ρ ω)
    {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (aux_sym_8921 : ∀ i, (σ i).totalDegree ≤ g) :
    AuxNs4373 (aux_sym_8316 g) θ (Sum.elim (eqns ρ) (aux_sym_104 k σ)) (aux_decl_105 (cardCoeffDef_2 (auxDef_35 σ) ω) (aux_sym_104 k σ)) := by
  obtain ⟨h1, ⟨μ, hμ, h_step_34433, h_step_41775⟩, hι, hr, hM, hg, hρ, hc⟩ := h
  obtain ⟨Q, h_step_16691, h_step_4604, hPQ, h_step_8187, hQ⟩ := aux_lem_29971 (by omega) (card_le_of_mvpoly_lem_2 hcard hr aux_sym_8921)
  have h_step_2166 : Q ≤ Q * Q := Nat.le_mul_of_pos_right _ h_step_8187
  have h_step_53135 : Q * Q ≤ Q ^ 4 := by
    rw [show Q ^ 4 = Q * Q * (Q * Q) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h_step_8187 h_step_8187)
  have h_step_41838 : 34 ≤ aux_sym_8316 g := by linarith only [hQ, h_step_53135, h_step_2166, h_step_8187]
  have aux_sym_3576 : g ≤ aux_sym_8316 g := by linarith only [hQ, h_step_53135, h_step_2166, h_step_16691]
  have hN : (r + 1) * (Fintype.card (auxDef_35 σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨h1, ⟨μ, hμ, (aux_sym_5167.V.aux_sym_7037.aux_lem_31905 Unit Unit g _ μ μ).1 aux_sym_3576 h_step_34433, h_step_41775⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have hNN := Nat.mul_le_mul hN hN
    have h2 : Fintype.card ι * (Fintype.card (auxDef_35 σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (r + 1) * (Fintype.card (auxDef_35 σ) * 3) ≤ Q * (3 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (r + 1) * Fintype.card ι' ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
    linarith only [hNN, h2, h3, h4, h_step_53135, hQ]
  · rw [dim, Nat.sub_add_cancel Fintype.card_pos]
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    linarith only [hN, h_step_53135, hQ]
  · show ω.M + 1 ≤ aux_sym_8316 g
    omega
  · show ω.g + Fintype.card (auxDef_35 σ × Fin 2) ≤ aux_sym_8316 g
    rw [Fintype.card_prod, Fintype.card_fin]
    linarith only [hg, h_step_16691, h_step_4604, h_step_2166, h_step_53135, hQ]
  · rintro ((⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩) | p)
    · exact aux_lem_20031 (of_mvpoly_lem_55 (of_mvpoly_lem_353 (mvpoly_lem_165 θ _) (mvpoly_lem_165 θ _)) (of_mvpoly_lem_353 (mvpoly_lem_165 θ _) (mvpoly_lem_165 θ _)))
        (by omega)
    · exact aux_lem_20031 (aux_sym_10035 _ (hρ i)) aux_sym_3576
    · refine aux_lem_20031 (?_ : AuxNs302 3 θ (aux_sym_282 (k := k) l s t)) (by omega)
      fin_cases t
      · show AuxNs302 3 θ (Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact of_mvpoly_lem_55 (of_mvpoly_lem_353 (mvpoly_lem_165 θ _) (mvpoly_lem_165 θ _)) (aux_lem_20031 (of_mvpoly_lem_52 (mvpoly_lem_165 θ _) 2) (by norm_num))
      · show AuxNs302 3 θ (Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none) : MvPolynomial _ k)
        exact of_mvpoly_lem_55 (of_mvpoly_lem_207 (mvpoly_lem_165 θ _) (mvpoly_lem_165 θ _)) (aux_lem_20031 (mvpoly_lem_165 θ _) (by norm_num))
      · show AuxNs302 3 θ (Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact of_mvpoly_lem_55 (of_mvpoly_lem_353 (mvpoly_lem_165 θ _) (mvpoly_lem_165 θ _)) (aux_lem_20031 (of_mvpoly_lem_52 (mvpoly_lem_165 θ _) 2) (by norm_num))
    · show AuxNs302 _ θ (aux_sym_104 k σ p)
      rw [aux_sym_104, ← Finset.sum_coe_sort]
      refine aux_lem_20031 (card_sum_of_mvpoly_lem fun α => of_mvpoly_lem_353 (mvpoly_lem_165 θ _)
        (card_prod_of_mvpoly_lem fun m => aux_lem_20031 (b := g) (of_mvpoly_lem_52 (mvpoly_lem_165 θ _) _) ?_)) ?_
      · rw [mul_one]
        exact aux_le_lem_5949 (aux_sym_8921 p.2) α.2 m
      · rw [Fintype.card_coe, Fintype.card_fin]
        have hs := aux_le_lem_8643 (σ p.2) (aux_sym_8921 p.2)
        have hs' : (g + 1) ^ (r + 1) ≤ Q := (Nat.pow_le_pow_right (by omega) hr).trans hPQ
        have h_step_47391 : (r + 1) * g ≤ Q * Q := Nat.mul_le_mul (by omega) h_step_16691
        linarith only [hs, hs', h_step_47391, h_step_2166, h_step_53135, hQ, h_step_8187]
  · intro a j j'
    show AuxNs302 _ θ (coeff (S := auxDef_35 σ) ω a j j')
    unfold coeff
    split
    · unfold mvpolyDef_250
      split_ifs
      · exact aux_lem_20031 (of_mvpoly_lem_353 (mvpoly_lem_165 θ _) (aux_sym_10035 _ (hc _ _ _))) (by omega)
      · exact aux_lem_10176 _
    · unfold mvpolyDef_37
      split_ifs
      · exact aux_lem_20031 (of_mvpoly_lem_320 (of_mvpoly_lem_52 (mvpoly_lem_165 θ _) _)) (by omega)
      · exact aux_lem_20031 (of_mvpoly_lem_353 (of_mvpoly_lem_52 (mvpoly_lem_165 θ _) _) (mvpoly_lem_165 θ _)) (by omega)
      · exact aux_lem_20031 (of_mvpoly_lem_52 (mvpoly_lem_165 θ _) _) (by omega)
      · exact aux_lem_10176 _

end AuxNs3019.AuxNs3294.AuxNs961
