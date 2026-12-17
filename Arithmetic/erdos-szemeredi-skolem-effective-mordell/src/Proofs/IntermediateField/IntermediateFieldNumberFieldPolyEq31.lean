module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly64
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6255

open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset

namespace AuxNs6534

section h_step_22859

variable {R F : Type} [Field R] [Field F] (z : AuxStruct13 R F)

private theorem aux_sym_6400 {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [AuxStruct13.val, h]

private theorem aux_lem_585 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hb, aux_sym_6400 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem aux_lem_432 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hb, aux_sym_6400 z (z.A.sub_mem ha hb), ← map_sub]
  rfl

private theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem prod_eq_of_finset_lem_14 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∏ i ∈ s, f i ∈ z.A ∧ z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨z.A.one_mem, aux_lem_319 z⟩
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨hA, aux_sym_6589⟩ := ih h'
    have aux_sym_8343 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨z.A.mul_mem aux_sym_8343 hA, by rw [aux_lem_585 z aux_sym_8343 hA, aux_sym_6589]⟩

private theorem aux_eq_lem_4258 {a : R} (ha : a ∈ z.A) (h0 : z.val a ≠ 0) (hinv : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, aux_sym_290])
  have h1 := aux_lem_585 z ha hinv
  rw [mul_inv_cancel₀ ha0, aux_lem_319] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end h_step_22859

section Bounds

variable {G : ℕ → ℕ}

private theorem aux_le_lem_2808 (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem aux_le_lem_1379 (hG : aux_sym_8606 G) (b : ℕ) : 4 ≤ G b := by
  have h : (2 : ℕ) ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (by norm_num : 4 = 2 ^ 2) ▸ h.trans (hG.2 b)

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact aux_le_lem_2808 hG _)

private theorem aux_le_lem_490 (hG : aux_sym_8606 G) {y : ℕ} (hy : 4 ≤ y) : 100 * y ≤ G y := by
  have h1 : 6 ^ 3 ≤ (y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (y + 2) ^ 4 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 100 * y ≤ (y + 2) * (y + 2) ^ 3 := by nlinarith
    _ = (y + 2) ^ 4 := by ring
    _ ≤ _ := h2
    _ ≤ G y := hG.2 y

private theorem aux_le_lem_3842 (hG : aux_sym_8606 G) {b a₁ a₂ a₃ a₄ : ℕ} (h₁ : a₁ ≤ G b) (h₂ : a₂ ≤ G b)
    (h₃ : a₃ ≤ G b) (h₄ : a₄ ≤ G b) : 16 * a₁ + 16 * a₂ + a₃ + a₄ + 64 ≤ G^[2] b := by
  have h4 := aux_le_lem_1379 hG b
  have h := aux_le_lem_490 hG h4
  rw [show G^[2] b = G (G b) from rfl]
  omega

end Bounds

private theorem aux_lem_21971 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH, he⟩

private theorem aux_nonempty_lem_48 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K}
    {ι : Type} [DecidableEq ι] (aux_sym_9549 : derivationLinIndepAlgHomDef) (hK : AuxNs699 k K) (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) :
    Nonempty (AuxNs447 P) := by
  obtain ⟨E, _, _, _, _, y, -, hadj, hind, aux_sym_2511⟩ := aux_sym_9549 k K P.L hK
  choose D h_step_3241 h_step_12033 using fun j => aux_sym_2511 (P.pd j) 0
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact ⟨{ E := E, y := y, independent := hind, adjoin_eq := hadj, pd := D, alg_hom_fld_35 := h_step_3241
           fld_897 := fun j f => by simp [h_step_12033] }⟩

end AuxNs6534

open AuxNs6534 in
theorem aux_lem_2081 : AuxNs6534 := by
  intro aux_sym_5794 h_step_19381 h_step_47995 h_step_20440 h_step_29835 h_step_10926 h_step_31127 h_step_17425 hPow h_step_13141 h_step_34158 h_step_14043 h_step_347 h_step_53438 h_step_40647 h_step_51424 h_step_9196 h_step_4434
    h_step_26759 h_step_3855 G G' h_step_51950 h_step_40887 h_step_39576 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hz
  have hG := h_step_51950.1
  obtain ⟨Γ, hcard, hrep, hΓ, hm⟩ := h_step_20440 G hG F K 𝓑 P₀ y g H q hS hPl hN
  have hGG' : ∀ b, G b ≤ G' b := fun b => (aux_le_lem_5421 hG (by norm_num : 1 ≤ 99) b).trans (h_step_51950.2 b)
  have hH : 0 ≤ H := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => AuxNs3019.aux_sym_6339 _).trans
    hS.height_le
  have aux_sym_7803 : G (G g) ≤ G' g := (aux_le_lem_5421 hG (by norm_num : 2 ≤ 99) g).trans (h_step_51950.2 g)
  refine ⟨Γ, hcard.trans (hGG' g), fun f hf => aux_lem_21971 (hrep f hf) aux_sym_7803
    (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_7803) (by linarith)), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  have aux_sym_8012 : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have h_step_49406 : ∀ j l, 𝓑.dual l ∈ (q j).1 := fun j l => ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
  have hsq : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    show 𝓑.t ^ (b.2 : ℕ) * 𝓑.dual b.1 ∈ (q j).1 from mul_mem (pow_mem (aux_sym_8012 j) _) (h_step_49406 j _)
  have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a => (hT.deriv i _ (hΓ.2.2.1 a)).1
  obtain ⟨P'⟩ := hPow F K hS.aux_sym_5632 𝓑.D (𝓑.AuxNs73 ⊕ M)
  obtain ⟨z', hz'⟩ := h_step_34158 F K 𝓑.D (𝓑.AuxNs73 ⊕ M) P' (Sum.elim q x) (by
    rintro (j | i) f hf
    · exact (hPl j).1 f hf
    · exact hx i f hf)
  obtain ⟨-, aux_sym_1515⟩ := h_step_47995 F K 𝓑 q M x P z P' z' h_step_13141 (fun j => (hPl j).1) hN hsq hsx hz hz' e D β
  obtain ⟨S', hS'⟩ := h_step_19381 P'.L F M L S z' fun j _ => by
    have h := hz'.const ((j : F)⁻¹)
    rw [map_inv₀, map_natCast] at h
    exact h
  obtain ⟨Y⟩ := aux_nonempty_lem_48 (𝓑 := 𝓑) h_step_14043 hS.aux_sym_5632 P'
  obtain ⟨𝒪⟩ := h_step_347 F K 𝓑 M P' Y
  obtain ⟨Φ, hΦ⟩ := h_step_10926 F K 𝓑 M P' Y e
  obtain ⟨Φ₀, h_step_53276⟩ := h_step_10926 F K 𝓑 M P' Y 0
  obtain ⟨i₀⟩ := ‹Nonempty M›
  have hconst : ∀ c : F, cardProdDef_3 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv i₀ _ hf).2 0 (Nat.zero_le _)
    obtain ⟨-, aux_sym_6589⟩ := hz'.mem (.inr i₀) _ (hT.deriv i₀ _ hf).1
    change z'.val _ = aux_sym_42 (x i₀) _ at aux_sym_6589
    rw [AlgHom.commutes, (hz'.const c).2] at aux_sym_6589
    rw [Function.iterate_zero, id, ← aux_sym_6589] at h
    simpa using h
  have h_step_8216 : ∀ e' : ℕ, aux_decl_270 P' e' ∈ z'.A ∧
      z'.val (aux_decl_270 P' e') = ∏ j, ((e' : F) - aux_sym_42 (q j) 𝓑.t) := by
    intro e'
    have hmem : ∀ j ∈ (univ : Finset 𝓑.AuxNs73), (e' : P'.L) - P'.x (.inl j) 𝓑.t ∈ z'.A ∧
        z'.val ((e' : P'.L) - P'.x (.inl j) 𝓑.t) = (e' : F) - aux_sym_42 (q j) 𝓑.t := by
      intro j _
      have hc := hz'.const (e' : F)
      rw [map_natCast] at hc
      obtain ⟨hA, aux_sym_6589⟩ := hz'.mem (.inl j) 𝓑.t (aux_sym_8012 j)
      exact ⟨z'.A.sub_mem hc.1 hA, by rw [aux_lem_432 z' hc.1 hA, hc.2, aux_sym_6589]; rfl⟩
    obtain ⟨hA, aux_sym_6589⟩ := prod_eq_of_finset_lem_14 z' univ _ fun j hj => (hmem j hj).1
    refine ⟨hA, ?_⟩
    rw [aux_decl_270, aux_sym_6589]
    exact Finset.prod_congr rfl fun j hj => (hmem j hj).2
  have hnz : ∀ e' ≤ Fintype.card 𝓑.AuxNs73, ∏ j, ((e' : F) - aux_sym_42 (q j) 𝓑.t) ≠ 0 := fun e' aux_sym_7719 =>
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hN.2.1 j e' aux_sym_7719).symm
  have h_step_28292 : ∀ e₁ ≤ Fintype.card 𝓑.AuxNs73, ∀ e₂ ≤ Fintype.card 𝓑.AuxNs73,
      aux_decl_270 P' e₁ / aux_decl_270 P' e₂ ∈ S'.V 0 2 (16 * (𝓑.m + Fintype.card 𝓑.AuxNs73 + 4)) := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨hA₁, hv₁⟩ := h_step_8216 e₁
    obtain ⟨hA₂, hv₂⟩ := h_step_8216 e₂
    have h0 : z'.val (aux_decl_270 P' e₂) ≠ 0 := by rw [hv₂]; exact hnz e₂ he₂
    have hinv := hz'.inv _ hA₂ h0
    rw [hS', div_eq_mul_inv]
    refine ⟨z'.A.mul_mem hA₁ hinv, ?_⟩
    rw [aux_lem_585 z' hA₁ hinv, aux_eq_lem_4258 z' hA₂ h0 hinv, hv₁, hv₂]
    have h := (S.mul_mem _ _ _ _ _ _ _ _ (hconst _ (Or.inr (Or.inr ⟨e₁, he₁, Or.inr (Or.inl rfl)⟩)))
      (hconst _ (Or.inr (Or.inr ⟨e₂, he₂, Or.inr (Or.inr rfl)⟩))))
    exact S.mono 0 2 2 0 _ le_rfl (Nat.zero_le _) (by simpa [one_add_one_eq_two] using h)
  have ht : 𝓑.t ∈ Γ := hΓ.1
  have hdiff : ∀ i (e' : ℕ), e' ≤ Fintype.card 𝓑.AuxNs73 →
      (P'.x (.inr i) 𝓑.t - (e' : P'.L))⁻¹ ∈ S'.V (Pi.single i 1) 0 0 := by
    intro i e' aux_sym_7719
    obtain ⟨aux_sym_8036, h_step_40194⟩ := hT.diff i (e' : F) (Or.inr (Or.inr ⟨e', aux_sym_7719, rfl⟩))
    obtain ⟨hxA, hxv⟩ := hz'.mem (.inr i) 𝓑.t (hT.deriv i _ ht).1
    change z'.val _ = aux_sym_42 (x i) 𝓑.t at hxv
    have hc := hz'.const (e' : F)
    rw [map_natCast] at hc
    have h_step_33724 := z'.A.sub_mem hxA hc.1
    have huv : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) = aux_sym_42 (x i) 𝓑.t - e' := by
      rw [aux_lem_432 z' hxA hc.1, hxv, hc.2]
    have h0 : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) ≠ 0 := by rw [huv]; exact sub_ne_zero.2 aux_sym_8036
    have hinv := hz'.inv _ h_step_33724 h0
    rw [hS']
    exact ⟨hinv, by rw [aux_eq_lem_4258 z' h_step_33724 h0 hinv, huv]; exact h_step_40194⟩
  set c := 16 * (𝓑.m + Fintype.card 𝓑.AuxNs73 + 4) with hc
  have hcoeff : ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.auxDef_2833 l n i) ∈
      S'.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j)) := by
    intro l n i j hnj
    have h := h_step_29835 aux_sym_5794 h_step_4434 F K 𝓑 y H q Γ M x L S P' z' Y 𝒪 hPl hN hΓ hx hz' hT l n i j hnj
    rw [hS']
    exact ⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩
  have h_step_47478 : ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.aux_decl_420 (Y.aux_sym_308 l n) a b ∈
      S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.aux_decl_420 (Y.aux_sym_308 l n) a b ∈ S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) := by
    intro l n a b hn
    have h := h_step_31127 aux_sym_5794 h_step_4434 F K 𝓑 y H q Γ M x L S P' z' Y e Φ hPl hN hΓ hx hz' hT he hΦ l n a b hn
    have h₀ := h_step_31127 aux_sym_5794 h_step_4434 F K 𝓑 y H q Γ M x L S P' z' Y 0 Φ₀ hPl hN hΓ hx hz' hT (Nat.zero_le _) h_step_53276 l n a b hn
    rw [hS', hS']
    exact ⟨⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩, ⟨h₀.1, by convert h₀.2 using 2; rw [hc]; ring⟩⟩
  have h_step_48458 : Fintype.card 𝓑.AuxNs73 ≤ g := hS.card_le
  have aux_sym_8433 : G^[2] (Fintype.card M + 𝓑.m + k) ≤ D := by
    have h₁ : Fintype.card M + 𝓑.m + k ≤ G^[2] (g + k) := by
      have := aux_le_lem_3842 hG (b := g + k) (a₁ := 0) (a₂ := 0) (a₃ := Fintype.card M + k) (a₄ := 𝓑.m)
        (Nat.zero_le _) (Nat.zero_le _) ((by omega : Fintype.card M + k ≤ g + k).trans (aux_le_lem_2808 hG _))
        (hm.trans (hG.1 (by omega)))
      omega
    calc G^[2] (Fintype.card M + 𝓑.m + k) ≤ G^[2] (G^[2] (g + k)) := (hG.1.iterate 2) h₁
      _ = G^[4] (g + k) := by rw [← Function.iterate_add_apply]
      _ ≤ G^[99] (g + k) := aux_le_lem_5421 hG (by norm_num) _
      _ ≤ G' (g + k) := h_step_51950.2 _
      _ ≤ D := hD
  have key := h_step_17425 G hG h_step_39576 h_step_3855 h_step_4434 h_step_26759 h_step_40647 h_step_51424 h_step_9196 F K 𝓑 M P' Y 𝒪 e Φ Φ₀ c k D L S' aux_sym_8433 hL
    hcoeff h_step_47478 (fun i => ⟨hdiff i e he, by simpa using hdiff i 0 (Nat.zero_le _)⟩)
    (h_step_28292 e he 0 (Nat.zero_le _)) (h_step_28292 0 (Nat.zero_le _) e he) β
  rw [hS'] at key
  rw [← aux_sym_1515]
  refine S.mono _ _ _ _ _ le_rfl ?_ key.2
  have h₁ : c + Fintype.card M + 𝓑.m + D ≤ G^[2] (g + D) := by
    have := aux_le_lem_3842 hG (b := g + D) (a₁ := 𝓑.m) (a₂ := Fintype.card 𝓑.AuxNs73)
      (a₃ := Fintype.card M + D) (a₄ := 𝓑.m) (hm.trans (hG.1 (by omega)))
      ((h_step_48458.trans (by omega : g ≤ g + D)).trans (aux_le_lem_2808 hG _))
      ((by omega : Fintype.card M + D ≤ g + D).trans (aux_le_lem_2808 hG _)) (hm.trans (hG.1 (by omega)))
    rw [hc]
    omega
  calc G^[3] (c + Fintype.card M + 𝓑.m + D) ≤ G^[3] (G^[2] (g + D)) := (hG.1.iterate 3) h₁
    _ = G^[5] (g + D) := by rw [← Function.iterate_add_apply]
    _ ≤ G^[99] (g + D) := aux_le_lem_5421 hG (by norm_num) _
    _ ≤ G' (g + D) := h_step_51950.2 _

end AuxNs3019.AuxNs6255
