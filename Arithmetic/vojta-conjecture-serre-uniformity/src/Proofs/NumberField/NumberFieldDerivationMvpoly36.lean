module
public import Proofs.NumberField.NumberFieldPlaceMvpolyDefs4
public import Proofs.NumberField.NumberFieldValuationDerivationNeZero
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.aux_sym_956.AuxNs4047 aux_sym_4157
open aux_sym_5167.aux_sym_6159 aux_sym_5167.aux_sym_6159.AuxNs4570

namespace AuxNs3537

theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 2 y (1 : K) := by
  obtain ⟨-, -, hX, hC, -, aux_sym_1264, -⟩ := aux_lem_31905 (Option τ) τ 1 1 (X none) (C (-1))
  refine ⟨X none + C (-1), fun h => ?_, aux_sym_1264 (hX none) (hC (-1) (by norm_num)), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

open Classical in
def mvpolyCardDef_11 {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) :
    MvPolynomial (Fin (Nat.card (auxDef_10191 w) + 1)) ℤ :=
  if h : w i = 0 then 0 else X (cardDef_124 w i h)

theorem aeval_eq_lem_136 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (i : ι) :
    aeval (aux_sym_313 w w) (mvpolyCardDef_11 w i) = w i := by
  unfold mvpolyCardDef_11
  split_ifs with h
  · rw [map_zero, h]
  · rw [aeval_X, aux_eq_lem_12153]

theorem aeval_eq_of_mvpoly_lem_189 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) {g : ℕ}
    {p : MvPolynomial ι ℤ} (hp : aux_sym_388 g p) :
    aux_sym_388 (2 * g) (aeval (mvpolyCardDef_11 w) p) ∧ aeval (aux_sym_313 w w) (aeval (mvpolyCardDef_11 w) p) = aeval w p := by
  obtain ⟨-, h0, hX, -, -, -, -, -, -, -, -, aux_sym_398, -⟩ :=
    aux_lem_31905 ι (Fin (Nat.card (auxDef_10191 w) + 1)) g 1 p 0
  obtain ⟨-, h_step_51736, hX', -⟩ := aux_lem_31905 (Fin (Nat.card (auxDef_10191 w) + 1)) ι 1 1 0 0
  refine ⟨?_, ?_⟩
  · have hb := aux_sym_398 hp (mvpolyCardDef_11 w) fun i => by
      unfold mvpolyCardDef_11
      split_ifs
      · exact h_step_51736
      · exact hX' _
    rwa [mul_one, ← two_mul] at hb
  · rw [aeval_eq_bind₁, aeval_bind₁]
    exact congrArg (fun v => aeval v p) (funext (aeval_eq_lem_136 w))

theorem aux_sym_3638 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (h_step_54047 : numberFieldDerivationMatrixDef_2) (h_step_35767 : AuxNs416.AuxNs4368.AuxNs1115) {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    {err : ℕ → ℕ → ℝ → ℝ} (h_step_27821 : AuxNs890.numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) A e err)
    {ι : Type} [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l)) (hw : ∀ o, aux_sym_9536 g (fun l => w (T l)) (w o))
    (f : Fin (n + 1) → K) (hf : ∀ i, AuxNs6360 g w (f i)) (h_step_34892 : BigDivisorialInternal k m (fun l => w (T l)) f)
    (aux_sym_8993 : IsTranscendenceBasis ℚ fun l => w (T l)) (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (hmn : m + n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : AuxNs3351 w w') :
    aux_sym_6190 (e ((g + 2) ^ 2) (finrank ℚ F)) (fun l => w' (T l)) ∨
      Height.logHeight (aux_sym_313 w w') / finrank ℚ F ≤
        err ((g + 2) ^ 2) (finrank ℚ F) (Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have h_step_15035 : matrixDetDef_14 aux_sym_1508 t ≠ 0 := ne_zero_of_derivation_lem_35 aux_sym_1508 t aux_sym_8993
  set P := aux_decl_605 w hgen aux_sym_1508
  set f' : Fin (P.n + 1) → P.K := fun i => f i * matrixDetDef_14 aux_sym_1508 t ^ m
  set s := (g + 2) ^ 2 with hs
  have hg3 : g + 3 ≤ s := by rw [hs]; nlinarith
  have h_step_46135 : 2 * g + m * n ≤ s := by
    have h1 : m * n ≤ (g + 1) * (g + 1) := (Nat.mul_le_mul (by omega) (by omega) : m * n ≤ _)
    rw [hs]; nlinarith
  have h_step_31127 : P.M ≤ Fintype.card ι := card_le_of_derivation_lem w hgen aux_sym_1508
  have hPx : ∀ l, aux_sym_9536 s t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · rw [P.x_zero]
      exact aux_sym_10705 (aux_lem_12297 t) (by omega)
    · exact aux_sym_10705 (hw _) (by omega)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_step_51764, h_step_29527⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, aux_sym_313 w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), aux_sym_313 w w' (T' l) = w' (T l) :=
    ⟨fun l => cardDef_124 w (T l) (htne l), fun l => aux_eq_lem_12153 w w _ (htne l),
      fun _ _ w' l => aux_eq_lem_12153 w w' _ (htne l)⟩
  have h_step_44540 : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_step_51764
  have aux_sym_4336 : ∀ i, f' i / P.aux_sym_10671 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [aux_lem_19218, show matrixDetDef_14 P.aux_sym_1508 (P.x ∘ T') = matrixDetDef_14 aux_sym_1508 t from
      congrArg (matrixDetDef_14 aux_sym_1508) h_step_44540]
    change f i * matrixDetDef_14 aux_sym_1508 t ^ m / (matrixDetDef_14 aux_sym_1508 t / ∏ l, aux_sym_313 w w (T' l)) ^ m = _
    simp only [h_step_51764]
    exact aux_eq_lem_6782 h_step_15035
  have h_step_40260 : ∀ i, AuxNs6360 s P.x (f' i / P.aux_sym_10671 (P.x ∘ T') ^ m) := by
    intro i
    rw [aux_sym_4336 i]
    obtain ⟨a, b', ha, hb', aux_sym_989, hab⟩ := hf i
    obtain ⟨aux_sym_2090, hae⟩ := aeval_eq_of_mvpoly_lem_189 w ha
    obtain ⟨hb2, hbe⟩ := aeval_eq_of_mvpoly_lem_189 w hb'
    let T'' : Fin n → Fin (Nat.card (auxDef_10191 w) + 1) := fun l => cardDef_124 w (T l) (htne l)
    refine ⟨aeval (mvpolyCardDef_11 w) a * (∏ l, X (T'' l)) ^ m, aeval (mvpolyCardDef_11 w) b',
      aux_sym_6714 (prod_of_mvpoly_lem_4 aux_sym_2090 T'' m) h_step_46135, aux_sym_6714 hb2 (by omega), ?_, ?_⟩
    · exact fun h => aux_sym_989 (hbe.symm.trans h)
    · have e1 : aeval (aux_sym_313 w w) (aeval (mvpolyCardDef_11 w) b') * (f i * (∏ l, t l) ^ m) =
          aeval (aux_sym_313 w w) (aeval (mvpolyCardDef_11 w) a * (∏ l, X (T'' l)) ^ m) := by
        rw [hbe, map_mul, map_pow, map_prod, hae]
        simp only [aeval_X, T'', aux_eq_lem_12153]
        rw [← mul_assoc, hab]
      exact e1
  have h_step_43326 : AuxNs890.auxDef_12992 s P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => aux_sym_413 _⟩, ?_, h_step_40260⟩
    · change P.M + 1 ≤ s
      omega
    · rw [h_step_44540]
      exact ht
    · intro l
      rw [h_step_44540]
      exact hPx l
    · change m + 0 + (n + 1) ≤ s
      omega
  have aux_sym_2075 : ∀ i, aevalDef_11 P m 0 (f' i) :=
    of_number_field_derivation_lem_3 h_step_54047 h_step_35767 w hgen aux_sym_1508 t htne h_step_15035 f h_step_34892
  have h_step_28292 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    of_number_field_lem_18 h_step_34892 (pow_ne_zero m h_step_15035)
  rcases h_step_27821 s P T' m f' h_step_43326 aux_sym_2075 h_step_28292 F (aux_sym_313 w w') (aux_sym_3909 hspec) with hE | hH
  · exact Or.inl (aux_lem_9384 (fun l => h_step_29527 F w' l) hE)
  · right
    have h0 : P.logSumDef_13 (aux_sym_313 w w') = 0 := eq_zero_of_number_field_derivation_lem w hgen aux_sym_1508 _
    rw [h0, mul_zero, zero_add] at hH
    exact hH

end AuxNs3537

open AuxNs3537 in
theorem aux_lem_15290 : AuxNs3537 := by
  intro h_step_19766 h_step_10585 h_step_54047 h_step_35767 A e err h_step_27821 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_step_34892 F _ _ _ x hx hxb
  have hgen : gen w = ⊤ := eq_of_intermediate_field_number_field_lem_6 V θ hb hθ
  have h_step_51228 : HasTrdeg2 k V.auxDef_212 n := of_number_field_lem_88 t w ht hw hgen
  have aux_sym_8993 : IsTranscendenceBasis ℚ t := aux_lem_31877 t w ht hw hgen
  obtain ⟨aux_sym_1508⟩ := h_step_10585 _ n (h_step_19766 k _ n h_step_51228)
  have h_step_38620 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have h_step_40366 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T h_step_38620
  obtain ⟨aux_sym_5996, h_step_35565⟩ : ∃ aux_sym_5996 : Option (Fin (V.M + 1)) → F,
      aux_sym_5996 = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : AuxNs3351 w aux_sym_5996 := h_step_35565 ▸ alg_hom_lem_149 V θ hb x hx hxb
  rcases aux_sym_3638 h_step_54047 h_step_35767 h_step_27821 w hgen (fun l => some (T l)) ht hw f hf h_step_34892 aux_sym_8993 aux_sym_1508
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) F aux_sym_5996 hspec with hE | hH
  · left
    have hyT : (fun l => aux_sym_5996 (some (T l))) = fun l => x (T l) / x b := by subst h_step_35565; rfl
    rw [hyT] at hE
    exact hE
  · right
    have h_step_21006 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hxy : Height.logHeight x ≤ Height.logHeight (aux_sym_313 w aux_sym_5996) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine le_of_number_field_lem_2 w aux_sym_5996 _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, aux_iff_lem_1876]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [h_step_35565, div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hxy h_step_21006.le).trans hH

end aux_sym_5167.AuxNs5494
