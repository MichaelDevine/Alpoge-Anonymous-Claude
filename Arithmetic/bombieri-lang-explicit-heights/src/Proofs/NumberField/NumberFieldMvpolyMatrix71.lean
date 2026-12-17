module
public import Proofs.NumberField.NumberFieldMvpolyMatrixLe24
public import Proofs.General.AuxLeLemmas67

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs1452
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_6479

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem aux_sym_9024 (hP : auxDef_4018 g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

theorem aux_lem_31562 (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (hD : aux_sym_8946.auxDef_5423 P T) {m k N : ℕ}
    {f : Fin N → P.K} (hf : auxDef_12992 g P T m k f) :
    (∀ i, aux_sym_9536 (G^[6] g) (P.x ∘ T) (f i) ∧ aux_sym_9536 (G^[6] g) (P.x ∘ T) (f i)⁻¹) ∧
    ∀ J : P.K, aux_sym_9536 (G^[6] g) (P.x ∘ T) J → ∀ i b,
      aux_sym_9536 (G^[8] g) (P.x ∘ T) (P.x b ^ k * J ^ m / f i) := by
  classical
  obtain ⟨h_step_32240, h_step_50180, -⟩ := hS
  obtain ⟨hP, aux_sym_1068, hq⟩ := hf
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij => hG.aux_sym_3857 hij le_rfl
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := auxDef_3148 P T hind
  have hx : ∀ b, aux_sym_9536 g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, aux_sym_9536 (G^[i] g) (P.x ∘ T) a → i ≤ j →
      aux_sym_9536 (G^[j] g) (P.x ∘ T) a :=
    fun h hij => aux_sym_10705 h (hmono hij)
  have mul : ∀ {i} {a b : P.K}, aux_sym_9536 (G^[i] g) (P.x ∘ T) a → aux_sym_9536 (G^[i] g) (P.x ∘ T) b →
      aux_sym_9536 (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by
    rw [← hs]; exact (h_step_32240 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, aux_sym_9536 (G^[i] g) (P.x ∘ T) a →
      aux_sym_9536 (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (h_step_32240 E _ _ _ ha ha).2.2.2.1
  have hxi : ∀ i b, aux_sym_9536 (G^[i] g) (P.x ∘ T) (P.x b) := fun i b =>
    up (i := 0) (hx b) (Nat.zero_le i)
  have zero : ∀ i, aux_sym_9536 (G^[i + 1] g) (P.x ∘ T) (0 : P.K) := fun i => by
    have h := (h_step_32240 E _ _ _ (hxi i 0) (hxi i 0)).2.2.2.2.2 0 (by simp)
    rw [hs, Int.cast_zero] at h
    exact h
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K),
      Fintype.card ι ≤ G^[i] g → (∀ a b, aux_sym_9536 (G^[i] g) (P.x ∘ T) (A a b)) →
      aux_sym_9536 (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (h_step_50180 E _ _).2 A hc hA
  have diag : ∀ (i : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → P.K),
      Fintype.card ι ≤ G^[i + 1] g →
      (∀ a, aux_sym_9536 (G^[i + 1] g) (P.x ∘ T) (v a)) →
      aux_sym_9536 (G^[i + 2] g) (P.x ∘ T) (Matrix.diagonal v).det := fun i _ _ _ v hc aux_sym_6589 => by
    refine det (i := i + 1) _ hc fun a b => ?_
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact aux_sym_6589 a
    · exact zero i
  have aux_sym_5952 : P.aux_sym_10671 (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := prod_eq_lem_104 hD
  have h_step_35628 : P.aux_sym_10671 (P.x ∘ T) ^ m ≠ 0 := by
    rw [aux_sym_5952]
    exact pow_ne_zero _ (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => P.x_ne _))
  have h_step_45809 : P.aux_sym_10671 (P.x ∘ T) ^ m =
      (Matrix.diagonal fun p : Fin P.n × Fin m => (P.x (T p.1))⁻¹).det := by
    rw [Matrix.det_diagonal, Fintype.prod_prod_type, aux_sym_5952]
    simp [Finset.prod_pow, Finset.prod_inv_distrib]
  have hJs : aux_sym_9536 (G^[2] g) (P.x ∘ T) (P.aux_sym_10671 (P.x ∘ T) ^ m) := by
    rw [h_step_45809]
    refine diag 0 _ ?_ fun p => ?_
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.aux_sym_351 (i := 0) (aux_sym_9024 hP) (by simp; omega)
    · exact inv (i := 0) (hx _)
  have hf1 : ∀ i, aux_sym_9536 (G^[3] g) (P.x ∘ T) (f i) := fun i => by
    have h_step_42409 : aux_sym_9536 (G^[1] g) (P.x ∘ T) (f i / P.aux_sym_10671 (P.x ∘ T) ^ m) := by
      rw [Function.iterate_one]; exact (h_step_50180 E g _).1 P.x _ hx (hq i)
    have h := mul (up h_step_42409 (by norm_num)) hJs
    rwa [div_mul_cancel₀ _ h_step_35628] at h
  have hf : ∀ i, aux_sym_9536 (G^[6] g) (P.x ∘ T) (f i) ∧ aux_sym_9536 (G^[6] g) (P.x ∘ T) (f i)⁻¹ :=
    fun i => ⟨up (hf1 i) (by norm_num), up (inv (hf1 i)) (by norm_num)⟩
  refine ⟨hf, fun J h_step_20185 i b => ?_⟩
  have aux_sym_8200 : P.x b ^ k * J ^ m / f i = (Matrix.diagonal (Sum.elim (fun _ : Fin k => P.x b)
      (Sum.elim (fun _ : Fin m => J) fun _ : Unit => (f i)⁻¹))).det := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp [div_eq_mul_inv, mul_assoc]
  rw [aux_sym_8200]
  refine up (diag 5 _ ?_ fun a => ?_) (by norm_num)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hG.aux_le_lem_9459 (5 + 1) g
    omega
  · rcases a with a | a | a
    · exact hxi _ b
    · exact h_step_20185
    · exact (hf i).2

theorem aux_lem_32088 (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (hD : aux_sym_8946.auxDef_5423 P T) {m k N t : ℕ}
    {f : Fin N → P.K} (hf : auxDef_12992 g P T m k f) (ht : t ≤ g) {u : Fin t → P.K}
    (hu : ∀ l, AuxNs6360 g P.x (u l)) :
    AuxNs302 P T (G^[8] g) m k u f := by
  obtain ⟨hc, hr, hu', hj, aux_sym_4336⟩ := aeval_lem_4 hG hS hf.1 hD u hu
  obtain ⟨h_step_6366, hquot⟩ := aux_lem_31562 hG hS hD hf
  have up : ∀ {a : P.K}, aux_sym_9536 (G^[6] g) (P.x ∘ T) a → aux_sym_9536 (G^[8] g) (P.x ∘ T) a :=
    fun h => aux_sym_10705 h (hG.aux_sym_3857 (by norm_num) le_rfl)
  have hM : P.M ≤ g := by have := hf.1.1; omega
  exact {
    card := aux_le_lem_5064 hG (aux_sym_9024 hf.1) hM ht
    coord := fun b => ⟨up (hc b).1, up (hc b).2⟩
    ratio := fun i b => up (hr i b)
    unit := fun l => ⟨up (hu' l).1, up (hu' l).2⟩
    jac := fun I I' => ⟨up (hj I I').1, up (hj I I').2.1, up (hj I I').2.2⟩
    form := fun j b => ⟨up (aux_sym_4336 j b).1, up (aux_sym_4336 j b).2⟩
    sec := fun i => ⟨up (h_step_6366 i).1, up (h_step_6366 i).2⟩
    quot := fun I b i => hquot _ (hj I I).1 i b }

end aux_sym_5167.AuxNs890.AuxNs1452
