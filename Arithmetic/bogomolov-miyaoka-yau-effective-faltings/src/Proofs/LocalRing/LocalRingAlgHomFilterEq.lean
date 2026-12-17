import Proofs.Submodule.SubmoduleLocalRingAlgHomEq

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V Module IsLocalRing ValuationFinrankNs4 Filter
open scoped Classical

namespace AuxNs974
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q₀ : Fin m → aux_sym_360 K L}

theorem aux_decl_159 (h : AuxStruct151) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : AuxNs6813 W f Q₀) (y : ∀ V : AuxNs5 L W, V.auxDef_206)
    (h1 : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1)
    (h2 : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.aux_decl_367 f = b'.aux_decl_367 f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) :
    ∃ x ∈ aux_sym_2147 W.toSubring f, ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 x = y V := by
  obtain ⟨aux_sym_7635, aux_sym_4725, hV, hb, -⟩ := h.basic K L W hW
  have aux_sym_5959 : ∀ V : AuxNs5 L W, aux_sym_6047 (ResidueField W) V.auxDef_206 := fun V => (hV V).1
  obtain ⟨hfin, -, -, aux_sym_7200, aux_sym_5657, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨-, ⟨c₀, t₀, D₀, E₀⟩, aux_sym_1264⟩ := h.sections K L W hW f ν.tr
  have ring : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.2.1 (b.1.aux_sym_27 f) ≤ 1 → f ∈ b.ring := fun b on e =>
    ((hb b).2 f).2.1.2 ⟨on.1, e⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    (eventually_mem_lem (φ := V.aux_sym_27 f) (y := y V) fun P e => h1 ⟨V, P⟩ on (ring ⟨V, P⟩ on e)).and
      (eventually_filter_le_lem_58 (((hV V).2.2.1 f).1 on) (2 * V.g - 1 + ν.aux_decl_114 V))).exists
  obtain ⟨c, aux_sym_1771, aux_sym_10316, aux_sym_9789⟩ := aux_sym_1264 c₀ c₀ n
  have pole : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → f ∉ b.aux_decl_367 f →
      b.2.ev (y b.1 / b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) = 0 := fun b on e => by
    have := aux_le_lem_397 fun s => e (aux_lem_5070 (.inl rfl) (ring b on s) (aux_sym_6336 rfl))
    refine b.2.aux_sym_4299 ?_
    rw [map_zero, sub_zero]
    refine lt_of_exp_lem_5 (b.1.aux_iff_lem_786.2 (c.unit b on)) ?_ (exp_iff_lem_10.1 (hn _ on).1 b.2)
    rw [← c.closed b on, aux_sym_9789, E₀ _ on, Finsupp.add_apply]
    omega
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => by rw [aux_sym_9789, E₀ _ on]; exact (hn V on).2) y ⟨fun V on => by
      rw [aux_sym_9789, E₀ _ on]
      exact aux_le_lem_9854 (le_add_of_nonneg_left (negPart_nonneg _)) (hn V on).1, fun b b' on aux_sym_10396 e => by
      by_cases s : f ∈ b.aux_decl_367 f
      · by_cases ne : b = b'
        · rw [ne]
        have t1 : c.t (b.aux_decl_367 f) = 1 := by rw [aux_sym_1771, t₀, ite_eq_left s, one_zpow, mul_one]
        rw [← e, t1, AuxNs5.aux_lem_22769, AuxNs5.aux_lem_22769, div_one, div_one]
        exact h2 b (huniq b b' on aux_sym_10396 e ne).1 b' (huniq b' b aux_sym_10396 on e.symm (Ne.symm ne)).1
          ((h.fld_2605 K L W hW f ν.tr _ (hb b).1).2.2.1 s) e
      · rw [pole b on s, pole b' aux_sym_10396 (e ▸ s)]⟩
  refine ⟨x, (aux_sym_5657 x).2 ⟨(aux_sym_7200 x).2 fun Q e => ?_, fun V on => (hx' V on).1⟩, fun V on => (hx' V on).2⟩
  simpa [aux_sym_10316, D₀, aux_eq_zero_lem_1402 e] using exp_iff_lem_10.1 hx Q

theorem aux_decl_455 (h : AuxStruct151) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : AuxNs6813 W f Q₀) (b : AuxNs364 L W)
    (on : b.1 ∈ aux_decl_481 W f) (off : b ∉ ν.N) (Q : aux_sym_360 K L) (hQ : aux_decl_367 W f (aux_sym_4787 W Q) = b.aux_decl_367 f) (u : L)
    (hu : u ∈ b.aux_decl_367 f) (o : b.2.aux_sym_61 (b.1.aux_sym_27 u) = 1) (z : Q.1 u < 1) :
    (∃ c : AuxNs4263 W f, c.D = aux_sym_283 Q ∧ c.E b.1 = aux_sym_283 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧ Q.aux_sym_61 u = 1 ∧
      ∀ Q' : aux_sym_360 K L, aux_decl_367 W f (aux_sym_4787 W Q') = b.aux_decl_367 f → Q'.1 u < 1 → Q' = Q := by
  obtain ⟨aux_sym_7635, aux_sym_4725, hV, hb, hs⟩ := h.basic K L W hW
  have aux_sym_5959 : ∀ V : AuxNs5 L W, aux_sym_6047 (ResidueField W) V.auxDef_206 := fun V => (hV V).1
  obtain ⟨-, huniq, aux_sym_8921, -⟩ := h.exact K L W hW f m Q₀ ν
  have only : ∀ b' : AuxNs364 L W, b'.1 ∈ aux_decl_481 W f → b'.aux_decl_367 f = b.aux_decl_367 f → b' = b := fun b' aux_sym_10396 e =>
    by_contra fun ne => off (huniq b b' on aux_sym_10396 e.symm (Ne.symm ne)).1
  have aux_sym_6612 : b.1.aux_sym_27 u ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at o
  have v1 := b.1.aux_iff_lem_786.1 aux_sym_6612
  have u0 : u ≠ 0 := fun e => aux_sym_6612 (e ▸ b.1.aux_sym_2057)
  let c : AuxNs4263 W f :=
    { t := fun O => if O = b.aux_decl_367 f then u⁻¹ else 1
      D := (aux_sym_3308 K u).filter fun Q' => aux_decl_367 W f (aux_sym_4787 W Q') = b.aux_decl_367 f
      E := Pi.single b.1 (aux_sym_283 b.2)
      unit := fun b' aux_sym_10396 => by
        split_ifs with e
        · rw [only b' aux_sym_10396 e, map_inv₀, v1, inv_one]
        · exact map_one _
      aux_sym_7162 := fun Q' => by
        rw [Finsupp.filter_apply, aux_eq_lem_1001]
        split_ifs <;> simp [aux_sym_360.aux_sym_61]
      closed := fun b' aux_sym_10396 => by
        split_ifs with e
        · rw [only b' aux_sym_10396 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.aux_eq_lem_11444 v1, ← o]
          simp [aux_sym_360.aux_sym_61]
        · rw [AuxNs5.aux_lem_22769, show b'.2.aux_sym_61 1 = 0 by simp [aux_sym_360.aux_sym_61], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have aux_sym_10316 : ∀ Q', c.D Q' = if aux_decl_367 W f (aux_sym_4787 W Q') = b.aux_decl_367 f then Q'.aux_sym_61 u else 0 := fun Q' => by
    rw [← aux_eq_lem_1001]; rfl
  have c1 : c.E b.1 = aux_sym_283 b.2 := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = 1 := by
    rw [aux_sym_8921 c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have key : ∀ Q' : aux_sym_360 K L, aux_decl_367 W f (aux_sym_4787 W Q') = b.aux_decl_367 f → Q'.1 u < 1 → aux_sym_283 Q' = c.D := fun Q' e z' =>
    aux_eq_lem_13734 (fun R => by
      rw [aux_sym_10316, Finsupp.single_apply]
      split_ifs with e1 e2 e2
      · exact e1 ▸ (Q'.aux_lem_281 u0).2 z'
      · exact (e2 (e1 ▸ e)).elim
      · exact (R.aux_lem_29087 u).2 (((hs R).2 u).2.1.1
          ((h.fld_2605 K L W hW f ν.tr _ (hs R).1).2.2.1 (e2 ▸ hu))).1
      · rfl) (by rw [deg, Finsupp.degree_single])
  refine ⟨⟨c, (key Q hQ z).symm, c1, c0⟩, ?_, fun Q' e z' => ?_⟩
  · have := aux_sym_10316 Q
    rwa [← key Q hQ z, Finsupp.single_eq_same, ite_eq_left hQ, eq_comm] at this
  · exact Finsupp.single_left_injective one_ne_zero ((key Q' e z').trans (key Q hQ z).symm)

theorem aux_sym_350 (h : AuxStruct151) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : AuxNs6813 W f Q₀) (b : AuxNs364 L W)
    (on : b.1 ∈ aux_decl_481 W f) (off : b ∉ ν.N) (Q : aux_sym_360 K L) (hQ : aux_decl_367 W f (aux_sym_4787 W Q) = b.aux_decl_367 f) :
    ∃ u ∈ b.aux_decl_367 f, b.2.aux_sym_61 (b.1.aux_sym_27 u) = 1 ∧ Q.1 u < 1 := by
  obtain ⟨aux_sym_7635, aux_sym_4725, hV, hb, hs⟩ := h.basic K L W hW
  have aux_sym_5959 : ∀ V : AuxNs5 L W, aux_sym_6047 (ResidueField W) V.auxDef_206 := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨h_step_6366, ⟨c₀, -, -, E₀⟩, aux_sym_1264⟩ := h.sections K L W hW f ν.tr
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    eventually_filter_le_lem_58 (((hV V).2.2.1 f).1 on) (2 * V.g + 1 + ν.aux_decl_114 V)).exists
  obtain ⟨c, -, -, aux_sym_9789⟩ := aux_sym_1264 c₀ c₀ n
  have hd : ∀ V ∈ aux_decl_481 W f, 2 * V.g + 1 + ν.aux_decl_114 V ≤ (c.E V).degree := fun V on => by
    rw [aux_sym_9789, E₀ _ on]; exact hn V on
  obtain ⟨y, hy, aux_sym_2778, aux_sym_3129⟩ := aux_lem_20505 h.aux_sym_5969 (c.E b.1) (aux_sym_124 ν.N b.1) (P := b.2) (mt aux_iff_lem_755.1 off)
    (le_trans (add_le_add_right (card_lem_101 ν b.1) _) (hd _ on))
  have zero : ∀ b' ∈ ν.N, b'.2.ev ((Pi.single b.1 y : ∀ V : AuxNs5 L W, V.auxDef_206) b'.1 / b'.1.aux_sym_27 (c.t (b'.aux_decl_367 f))) = 0 := by
    obtain ⟨V, P⟩ := b
    rintro ⟨V', P'⟩ hN
    by_cases s : V' = V
    · subst s
      rw [Pi.single_eq_same]
      refine P'.aux_sym_4299 ?_
      rw [map_zero, sub_zero]
      refine lt_of_exp_lem_5 (V'.aux_iff_lem_786.2 (c.unit ⟨V', P'⟩ on)) ?_ (aux_sym_3129 P' (aux_iff_lem_755.2 hN))
      exact (sub_one_lt _).trans_eq (c.closed ⟨V', P'⟩ on)
    · rw [Pi.single_eq_of_ne s]
      exact P'.aux_sym_4299 (by simp)
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => le_trans (by omega) (hd V on)) (Pi.single b.1 y) ⟨fun V _ => by
      by_cases s : V = b.1
      · subst s
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne s]
        exact zero_mem _, fun b₁ b₂ h_step_6862 h_step_24966 e => by
      by_cases ne : b₁ = b₂
      · rw [ne]
      · rw [zero _ (huniq _ _ h_step_6862 h_step_24966 e ne).1, zero _ (huniq _ _ h_step_24966 h_step_6862 e.symm (Ne.symm ne)).1]⟩
  have mem : x / c.t (b.aux_decl_367 f) ∈ b.aux_decl_367 f :=
    ((h_step_6366 c).2 x hx fun V on => (hx' V on).1).1 _ (hb b).1 ((hb b).2 f).1
  generalize hu : x / c.t (b.aux_decl_367 f) = u at mem
  have o : b.2.1 (b.1.aux_sym_27 u) = WithZero.exp (-1) := by
    rw [← hu, b.1.aux_eq_lem_15086 (hx' _ on).1 (c.unit b on), (hx' _ on).2, Pi.single_eq_same, map_div₀, aux_sym_2778,
      b.2.aux_eq_lem_12141 (b.1.aux_iff_lem_786.2 (c.unit b on)), ← c.closed b on, ← WithZero.exp_sub, sub_sub_cancel_left]
  have lw := h.fld_2605 K L W hW f ν.tr _ (hb b).1
  have h_step_20920 : u ∈ b.1.V := (((hb b).2 u).2.1.1 (lw.2.2.1 mem)).1
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := ((hs Q).2 u).2.2.1 (((lw.2.2.2.2.2.2.2.1 _ (hs Q).1).1 hQ.symm u mem).2
    (((hb b).2 u).2.2.2 ⟨h_step_20920, IntermediateFieldValuationNs10.aux_lem_166.2 o.le⟩))
  have aux_sym_9400 : Q.ev u ∈ W := (W.valuation_le_one_iff _).1 aux_sym_1492.le
  refine ⟨u - algebraMap K L (Q.ev u), sub_mem mem (alg_hom_mem_lem_27 aux_sym_9400), ?_, Q.aux_lem_12156 aux_sym_1323⟩
  rw [b.1.aux_eq_lem_5028 h_step_20920 ((b.1.above _).2 aux_sym_9400), b.1.aux_sym_4371 ⟨_, aux_sym_9400⟩,
    (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 aux_sym_1492), map_zero, sub_zero, eq_of_exp_lem_5 o, neg_neg]

end AuxNs974

theorem aux_lem_33150 (h : AuxStruct151) : AuxNs3403 := by
  intro K L _ _ _ _ _ _ W hW f m Q₀ ν
  refine ⟨AuxNs974.aux_decl_159 h hW ν, fun b on off Q hQ =>
    ⟨?_, fun u hu o z => (AuxNs974.aux_decl_455 h hW ν b on off Q hQ u hu o z).2⟩⟩
  obtain ⟨u, hu, o, z⟩ := AuxNs974.aux_sym_350 h hW ν b on off Q hQ
  exact (AuxNs974.aux_decl_455 h hW ν b on off Q hQ u hu o z).1

end aux_sym_5167.AuxNs99
