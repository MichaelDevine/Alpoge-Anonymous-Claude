module
public import Proofs.NumberField.NumberFieldFinsetSumDefs
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.ZMod.ZmodCardInjective2
public import Proofs.NumberField.NumberFieldZmodFinsuppEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs1938

theorem zmod_lem_160 (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') (x : ℕ) (y : ZMod m) :
    ((((x : ℤ) + (s : ℤ) * (y.val : ℤ)) : ℤ) : ZMod m') =
      ((((x : ZMod s)).val + s * (y + ((x / s : ℕ) : ZMod m)).val : ℕ) : ZMod m') := by
  have e : y + ((x / s : ℕ) : ZMod m) = ((y.val + x / s : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ZMod.val_natCast, e, ZMod.val_natCast, ← zmod_eq_lem_192 s m m' x y.val hm]
  push_cast
  ring

end AuxNs1938

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace AuxNs6046
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_le_lem_815 : ∀ d k, G.n - k = d → k ≤ G.n → AuxNs2909 (fun ω => zmodDef_268 b (G.M k) (G.aux_sym_7269 k ω)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = G.n := by omega
    subst hk'
    have hM : G.B₀ = G.M G.n := (NumberFieldZmodNs3.aux_eq_lem_6167 G).symm
    have h := aux_sym_1069.aux_lem_17925 (NumberFieldZmodNs3.aux_lem_3392 G)
      (Equiv.piCongrRight fun _ : D => (ZMod.ringEquivCongr hM).toEquiv)
    convert h using 1
    funext ω
    funext j
    apply ZMod.val_injective
    rw [NumberFieldZmodNs3.aux_eq_lem_16287 G ω, NumberFieldZmodNs3.zmod_eq_lem_17, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [← hM]; exact ZMod.val_lt _)]
    simp only [Equiv.piCongrRight_apply, Pi.map_apply]
    exact (ZMod.ringEquivCongr_val hM (G.Z ω j)).symm
  | succ d ih =>
    intro k hd hk
    have aux_sym_11025 : k < G.n := by omega
    have : NeZero G.s := ⟨(NumberFieldZmodNs3.aux_lt_lem_736 G).ne'⟩
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk : G.s * G.M (k + 1) = G.M k := (NumberFieldZmodNs3.aux_eq_lem_11205 G aux_sym_11025).symm
    have h_step_45126 := Indep.aux_sym_4519 hY (NumberFieldZmodNs3.aux_lem_15121 G aux_sym_11025).symm
      (fun x : aux_sym_8728 D (G.aux_sym_10933 k) => Equiv.addRight (fun j => (((x j).val / G.s : ℕ) : ZMod (G.M (k + 1)))))
    have hs := NumberFieldZmodNs3.aux_lem_958 G k
    have hA : AuxNs2909 (fun ω => fun j => (((G.X k ω j).val : ℕ) : ZMod G.s)) := by
      have hf : Function.Surjective ((ZMod.castHom hs (ZMod G.s)).toAddMonoidHom.compLeft D) := by
        intro y
        choose f hf using fun j => ZMod.ringHom_surjective (ZMod.castHom hs (ZMod G.s)) (y j)
        exact ⟨f, funext hf⟩
      have h := AuxNs2909.comp (NumberFieldZmodNs3.aux_lem_26675 G aux_sym_11025) (aux_lem_30302 _ hf)
      convert h using 1
      funext ω
      funext j
      exact (ZMod.cast_eq_val (G.X k ω j)).symm
    have h_step_44914 := h_step_45126.2.symm.mono
      (aux_sym_1069.aux_lem_24822 (G.X k) fun x : aux_sym_8728 D (G.aux_sym_10933 k) => fun j => (((x j).val : ℕ) : ZMod G.s))
      (aux_sym_1069.aux_lem_22342 _)
    have hP := aux_sym_3104.2 ⟨hA, h_step_45126.1, h_step_44914⟩
    have hR := aux_sym_1069.aux_lem_17925 hP (AuxNs1938.zmodDef_87 (D := D) G.s (G.M (k + 1)) (G.M k) hMk)
    convert hR using 1
    funext ω
    funext j
    rw [AuxNs1938.zmod_eq_lem_221, NumberFieldZmodNs3.aux_eq_lem_11650 G aux_sym_11025 ω, aux_eq_lem_2846 b,
      show ∀ t, zmodDef_268 b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl,
      map_add, Finsupp.add_apply, aux_eq_lem_9834 b, NumberFieldZmodNs3.aux_eq_lem_582,
      NumberFieldZmodNs3.aux_eq_lem_15908 G (by omega : k + 1 ≤ G.n)]
    exact AuxNs1938.zmod_lem_160 G.s (G.M (k + 1)) (G.M k) hMk _ _

theorem aux_lem_26744 {k : ℕ} (hk : k ≤ G.n) : AuxNs2909 (fun ω => zmodDef_268 b (G.M k) (G.aux_sym_7269 k ω)) :=
  G.aux_le_lem_815 _ k rfl hk

theorem aux_eq_lem_1288 {k : ℕ} (hk : k ≤ G.n) : (fun ω => aux_sym_1850 b (zmodDef_268 b (G.M k) (G.aux_sym_7269 k ω))) = G.aux_sym_7269 k := by
  funext ω
  exact NumberFieldZmodNs3.aux_eq_lem_12816 G hk ω

theorem aux_le_lem_1702 {k : ℕ} (hk : k ≤ G.n) :
    auxDef_10189 (G.aux_sym_7269 k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) :=
  NumberFieldZmodNs3.aux_le_lem_1702 G hk

theorem aux_le_lem_6784 {k : ℕ} (hk : k < G.n) :
    aux_sym_297 (fun ω => G.aux_sym_7269 k ω ≠ aux_sym_1850 b (G.X k ω) + (G.s : 𝓞 L) * G.aux_sym_7269 (k + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
  have : NeZero G.s := ⟨(NumberFieldZmodNs3.aux_lt_lem_736 G).ne'⟩
  have hY := G.aux_lem_26744 (k := k + 1) (by omega)
  have hind : Indep (fun ω => zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω))
      (fun ω => (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) :=
    (NumberFieldZmodNs3.aux_lem_15121 G hk).symm.mono (aux_sym_1069.aux_lem_22342 _)
      (aux_sym_1069.aux_lem_24822 (G.X k) fun x : aux_sym_8728 D (G.aux_sym_10933 k) =>
        b.equivFun.symm (fun j => (((x j).val / G.s : ℕ) : ℤ)))
  have hB : ∀ ω, finsetDef_86 b (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) ≤ G.M (k + 1) / G.u := by
    intro ω
    simp only [finsetDef_86]
    refine Finset.sup_le fun j _ => ?_
    rw [NumberFieldZmodNs3.aux_eq_lem_3075, Int.natAbs_natCast]
    have hx : (G.X k ω j).val < G.M (k + 1) * G.u :=
      (ZMod.val_lt (G.X k ω j)).trans_eq (by show G.aux_sym_10933 k = _; rw [NumberFieldZmodNs3.aux_eq_lem_1090 G k, mul_comm])
    rw [NumberFieldZmodNs3.aux_eq_lem_15611 G, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ((Nat.div_lt_iff_lt_mul (NumberFieldZmodNs3.aux_lt_lem_293 G)).2 hx).le
  have h := card_le_lem_85 b hY hind hB
  have hu : (0 : ℝ) < G.u := by exact_mod_cast NumberFieldZmodNs3.aux_lt_lem_293 G
  have aux_sym_7333 : (0 : ℝ) < G.M (k + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : ((G.M (k + 1) / G.u : ℕ) : ℝ) = (G.M (k + 1) : ℝ) / G.u :=
    Nat.cast_div (NumberFieldZmodNs3.aux_lem_27207 G _) hu.ne'
  refine (aux_sym_1069.aux_eq_lem_4678 fun ω => ?_).trans_le (h.trans (le_of_eq ?_))
  swap
  · rw [hc, mul_div_assoc, div_right_comm, div_self aux_sym_7333.ne', mul_one_div]
  rw [ne_eq, ne_eq, b.ext_elem_iff, b.ext_elem_iff]
  refine not_congr (forall_congr' fun j => ?_)
  clear h hind hB hY hc
  have hMk : G.M k = G.s * G.M (k + 1) := NumberFieldZmodNs3.aux_eq_lem_11205 G hk
  have hW : b.repr (aux_sym_1850 b (G.X k ω) + (G.s : 𝓞 L) * G.aux_sym_7269 (k + 1) ω) j =
      (((G.X k ω j).val + G.s * (zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω) j).val : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, aux_eq_lem_9834 b, NumberFieldZmodNs3.aux_eq_lem_582,
      NumberFieldZmodNs3.aux_eq_lem_15908 G (by omega : k + 1 ≤ G.n)]
    push_cast
    ring
  have h1 : b.repr (G.aux_sym_7269 k ω) j = ((((G.X k ω j).val + G.s * (zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω) j).val) % G.M k : ℕ) : ℤ) := by
    rw [NumberFieldZmodNs3.aux_eq_lem_11650 G hk ω, aux_eq_lem_9834 b,
      show ∀ t, zmodDef_268 b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl, hW,
      Int.cast_natCast, ZMod.val_natCast]
  have e2 : auxDef_3892 b (zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j =
      (((zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ZMod (G.M (k + 1))) := by
    show (zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω) j) + ((b.repr (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j : ℤ) : ZMod (G.M (k + 1))) = _
    rw [NumberFieldZmodNs3.aux_eq_lem_3075, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : b.repr (aux_sym_1850 b (auxDef_3892 b (zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))))) j =
      ((((zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω) j).val + (G.X k ω j).val / G.s) % G.M (k + 1) : ℕ) : ℤ) := by
    rw [aux_eq_lem_9834 b, e2, ZMod.val_natCast]
  have h3 : b.repr (aux_sym_1850 b (zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω)) + (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) j =
      (((zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, aux_eq_lem_9834 b, NumberFieldZmodNs3.aux_eq_lem_3075]
    push_cast
    ring
  rw [h1, hW, h2, h3, Nat.cast_inj, Nat.cast_inj, ← not_iff_not, ← ne_eq, ← ne_eq,
    AuxNs1938.aux_iff_lem_646 _ _ (Nat.pos_of_ne_zero (NeZero.ne _)),
    AuxNs1938.aux_iff_lem_646 _ _ (Nat.pos_of_ne_zero (NeZero.ne _)), hMk]
  exact AuxNs1938.aux_iff_lem_534 _ _ _ _ (NumberFieldZmodNs3.aux_lt_lem_736 G)

theorem aux_lem_4717 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    AuxNs2909 (fun ω => zmodDef_268 b (G.aux_sym_10933 k) (G.small (G.aux_sym_6888 c₀) k ω)) := by
  have h := (Indep.aux_sym_4519 (NumberFieldZmodNs3.aux_lem_26675 G hk) (NumberFieldZmodNs3.aux_lem_14304 G c₀ hk)
    fun y : 𝓞 L => Equiv.addRight (zmodDef_268 b (G.aux_sym_10933 k) (G.π k * y))).1
  convert h using 1
  funext ω
  rw [NumberFieldZmodNs3.aux_lem_434 G _ hk ω, aux_eq_lem_2846 b, aux_eq_lem_9790 b, aux_eq_lem_2846 b]
  rfl

theorem aux_eq_lem_9434 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    (fun ω => aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 k) (G.small (G.aux_sym_6888 c₀) k ω))) = G.small (G.aux_sym_6888 c₀) k := by
  funext ω
  rw [NumberFieldZmodNs3.aux_lem_434 G _ hk ω, aux_eq_lem_2846 b]

theorem aux_le_lem_1855 (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    auxDef_10189 (G.small (G.aux_sym_6888 c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) :=
  NumberFieldZmodNs3.aux_le_lem_1855 G c₀ hk

theorem aux_le_lem_5651 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    aux_sym_297 (fun ω => G.small (G.aux_sym_6888 c₀) k ω ≠ aux_sym_1850 b (G.X k ω) + G.π k * G.small (G.aux_sym_6888 c₀) (k + 1) ω) ≤
      1 / (G.u : ℝ) := by
  have hind : Indep (G.X k) (fun ω => G.π k * G.small (G.aux_sym_6888 c₀) (k + 1) ω) :=
    (NumberFieldZmodNs3.aux_lem_14304 G c₀ hk).mono (aux_sym_1069.aux_lem_22342 _)
      (aux_sym_1069.aux_lem_24822 (G.small (G.aux_sym_6888 c₀) (k + 1)) fun y => G.π k * y)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast NumberFieldZmodNs3.aux_lt_lem_293 G
  have hc1 : 1 ≤ c := G.law.one_le
  have hH := G.fld_2980
  obtain ⟨side, h_step_51285, h_step_26319⟩ : ∃ side : ℕ, (∀ ω, finsetDef_86 b (G.small (G.aux_sym_6888 c₀) (k + 1) ω) ≤ side) ∧
      c ^ 4 * G.aux_sym_2665 * side * G.u ≤ G.aux_sym_10933 k := by
    rcases Nat.lt_or_ge (k + 1) G.n with hlt | aux_sym_1561
    · refine ⟨G.aux_sym_10933 (k + 1), fun ω => ?_, ?_⟩
      · rw [NumberFieldZmodNs3.aux_lem_434 G _ hlt ω]
        exact (aux_lt_lem_1163 b _).le
      · have e : (G.aux_sym_10933 k : ℝ) = (G.u : ℝ) * ((G.aux_sym_10933 (k + 1) : ℝ) * (G.u : ℝ)) := by
          rw [NumberFieldZmodNs3.aux_eq_lem_9075 G hlt, NumberFieldZmodNs3.aux_eq_lem_15611 G]
          push_cast
          ring
        rw [e]
        have h0 : (0 : ℝ) ≤ (G.aux_sym_10933 (k + 1) : ℝ) * (G.u : ℝ) := by positivity
        calc c ^ 4 * G.aux_sym_2665 * (G.aux_sym_10933 (k + 1) : ℝ) * G.u = c ^ 4 * G.aux_sym_2665 * ((G.aux_sym_10933 (k + 1) : ℝ) * (G.u : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.aux_sym_10933 (k + 1) : ℝ) * (G.u : ℝ)) := mul_le_mul_of_nonneg_right G.le_u h0
    · have aux_sym_11025 : k + 1 = G.n := by omega
      refine ⟨G.aux_sym_447, fun ω => ?_, ?_⟩
      · rw [aux_sym_11025, NumberFieldZmodNs3.aux_eq_lem_4023    G]
        rcases hc with rfl | rfl
        · simp [AuxNs6046.aux_sym_6888, finsetDef_86]
        · simp only [AuxNs6046.aux_sym_6888, Int.cast_one, one_mul]
          exact (aux_lt_lem_1163 b _).le
      · have e : (G.aux_sym_10933 k : ℝ) = (G.B₀ : ℝ) * (G.u : ℝ) := by
          rw [NumberFieldZmodNs3.aux_eq_lem_7057 G         aux_sym_11025]
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right G.fld_2301 hu.le
  have hB : ∀ ω, finsetDef_86 b (G.π k * G.small (G.aux_sym_6888 c₀) (k + 1) ω) ≤ ⌊c ^ 3 * G.aux_sym_2665 * side⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (finsetDef_86 b (G.π k * G.small (G.aux_sym_6888 c₀) (k + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house (G.π k : L) * finsetDef_86 b (G.small (G.aux_sym_6888 c₀) (k + 1) ω) :=
          G.law.number_field_le_lem_8 _ _
      _ ≤ c ^ 3 * G.aux_sym_2665 * side := by
          have h1 : (finsetDef_86 b (G.small (G.aux_sym_6888 c₀) (k + 1) ω) : ℝ) ≤ side := by exact_mod_cast h_step_51285 ω
          have h2 := G.aux_sym_7599 k
          have h3 : 0 ≤ NumberField.house (G.π k : L) := NumberField.house_nonneg _
          gcongr
  have h := card_le_lem_85 b (NumberFieldZmodNs3.aux_lem_26675 G hk) hind hB
  refine (aux_sym_1069.aux_eq_lem_4678 fun ω => ?_).trans_le (h.trans ?_)
  · rw [NumberFieldZmodNs3.aux_lem_434 G _ hk ω, aux_eq_lem_9790 b, aux_eq_lem_2846 b]
    rfl
  · have hN : (0 : ℝ) < G.aux_sym_10933 k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hfl : (⌊c ^ 3 * G.aux_sym_2665 * side⌋₊ : ℝ) ≤ c ^ 3 * G.aux_sym_2665 * side := Nat.floor_le (by positivity)
    have hcard : (Fintype.card D : ℝ)      ≤ c := G.law.card_le
    rw [div_le_div_iff₀ hN hu]
    calc (Fintype.card D : ℝ) * (⌊c ^      3 * G.aux_sym_2665 * side⌋₊ : ℝ) * G.u ≤ c * (c ^ 3 * G.aux_sym_2665 * side) * G.u := by
          apply mul_le_mul_of_nonneg_right _ hu.le
          exact mul_le_mul hcard hfl (by   positivity) (by linarith)
      _ = c ^ 4 * G.aux_sym_2665 * side * G.u := by ring
      _ ≤ G.aux_sym_10933 k := h_step_26319
      _ = 1 * G.aux_sym_10933 k := by ring

end AuxNs6046
end aux_sym_9833.Field
