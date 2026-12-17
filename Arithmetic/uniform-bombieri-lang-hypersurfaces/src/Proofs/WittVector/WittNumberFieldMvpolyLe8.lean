module
public import Proofs.WittVector.WittNumberFieldPlace5

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

private theorem aux_le_lem_4950 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem aux_lem_27607 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (aux_le_lem_4950 hG) m _

private theorem aux_le_lem_9836 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem aux_le_lem_9459 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [aux_le_lem_9836 hG (G^[i] b)]

private theorem aux_le_lem_5201 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [aux_le_lem_9836 hG (G^[i] b), Nat.mul_le_mul hx hy]

private theorem aux_le_lem_1331 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem aux_le_lem_4573 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [aux_sym_7133] using Real.log_nonneg h

private theorem aux_le_lem_8466 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ aux_sym_2211 x :=
  Real.log_nonneg (le_max_left _ _)

private theorem aux_le_lem_1894 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    submoduleDef_45 p (fun _ : ν => n) K 1 (k : ℝ) ≤ submoduleDef_45 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  aux_sym_6919.2 fun b hb => (aux_sym_6919.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem aux_le_lem_3350 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (h : k ≤ k') :
    aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_1894 h))

private theorem of_witt_mvpoly_lem_23 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : AuxNs2862 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    AuxNs2862 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_step_8519, h_step_34179, hH⟩ := h
  refine ⟨𝒳, h1.trans (aux_le_lem_1894 hk), h2, fun Q hQ => ?_, H, h_step_8519, h_step_34179,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (aux_le_lem_3350 _ hk) _) (aux_le_lem_1894 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, aux_le_lem_1894 hk hB,
    SetLike.le_def.1 (mul_le_mul' (aux_le_lem_3350 _ hk) (aux_le_lem_1894 hk)) hB'⟩

private theorem of_number_field_mvpoly_lem_17 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : AuxNs6790 den num k ρ J c z τ M) (hk : k ≤ k') (aux_sym_5952 : 0 ≤ J) :
    AuxNs6790 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  aux_sym_3930 := h.aux_sym_3930
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) aux_sym_5952)⟩

theorem aux_lem_31189 : AuxNs1132 := by
  intro G G' hGG' aux_sym_4487 bound aux_sym_7389 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum
    hr
  classical
  have hG := hGG'.1
  obtain ⟨t, ht, h_step_12634⟩ := aux_sym_4487 n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', h_step_19626, hk'⟩ := h_step_12634 k κ a
  set g₁ : ℕ := g + a + a + (E + k') with hg₁
  have h_step_34859 : g ≤ g₁ := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g₁ := by
    have : max k k' ≤ k + k' := max_le (by omega) (by omega)
    omega
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hr) (Nat.cast_nonneg g)
  have hr₁ : 1 ≤ (g₁ : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_34859) hr0.le)
  obtain ⟨ρ, hρ, h_step_7688⟩ := aux_sym_7389 γ α β σ den num e u n (max k k') d a a κ E g₁ r hn hsize
    (aux_sym_6714 hden h_step_34859) (fun l => aux_sym_6714 (hnum l) h_step_34859) hr₁
  have h_step_22640 : 0 < ρ := pos_of_mul_pos_right (one_pos.trans_le hρ) (Nat.cast_nonneg _)
  have hbound : G g₁ ≤ G' g := by
    have hgi : ∀ i, g ≤ G^[i] g := fun i => aux_lem_27607 hG (Nat.zero_le i) g
    have up : ∀ {x} i, x ≤ g → x ≤ G^[i] g := fun i hx => hx.trans (hgi i)
    have lift : ∀ {x i} j, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun _ hx hij =>
      hx.trans (aux_lem_27607 hG hij g)
    have aux_sym_4050 : t ≤ G^[2] g :=
      ht.trans (aux_le_lem_1331 hG (aux_le_lem_9459 hG (up 0 (by omega)) (hgi 0)))
    have h_step_33918 : a ≤ G^[6] g :=
      aux_le_lem_5201 hG (up 5 (by omega)) (aux_le_lem_9459 hG (aux_le_lem_5201 hG
        (aux_le_lem_5201 hG (up 2 (by omega)) (up 2 (by omega))) (lift 3 aux_sym_4050 (by norm_num)))
        (up 4 (by omega)))
    have hs : n + g + k + κ + a ≤ G^[7] g :=
      (show n + g + k + κ + a ≤ (g + g) + a by omega).trans
        (aux_le_lem_9459 hG (lift 6 (aux_le_lem_9459 hG (hgi 0) (hgi 0)) (by norm_num)) h_step_33918)
    have h_step_36631 : g₁ ≤ G^[9] g :=
      aux_le_lem_9459 hG (aux_le_lem_9459 hG (lift 7 (aux_le_lem_9459 hG (hgi 6) h_step_33918) le_rfl)
        (lift 7 h_step_33918 (by norm_num))) (h_step_19626.trans (aux_le_lem_1331 hG hs))
    exact (aux_le_lem_1331 hG h_step_36631).trans ((aux_lem_27607 hG (by norm_num) g).trans
      (hGG'.2 g))
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hbound) h_step_22640.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm aux_sym_9871 => ?_⟩
  have aux_sym_5952 : 0 < J :=
    pos_of_mul_pos_right ((one_pos.trans_le (aux_le_lem_4573 F)).trans_le hP.discr) h_step_22640.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l =>
    ⟨(mul_nonneg_iff_of_pos_right aux_sym_5952).1 ((aux_le_lem_8466 _).trans (hP.size l).1), (hP.size l).2⟩
  refine h_step_7688 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (of_number_field_mvpoly_lem_17 hP (le_max_left _ _) aux_sym_5952.le) (by positivity) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      have aux_sym_6142 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_step_41104 s h_step_33510
    exact of_witt_mvpoly_lem_23 (hk' p (aux_sym_1256.aux_sym_7932 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) ((bound γ α den g hden).1 _ _)
      (fun l => (bound γ α (num l) g (hnum l)).1 _ _) h_step_33510 hτ
      (aux_sym_9871 p (lt_of_le_of_lt (le_max_left _ _) hp) h_step_41104 s)) (le_max_right _ _)

end aux_sym_5167.V.aux_sym_7037.AuxNs207
