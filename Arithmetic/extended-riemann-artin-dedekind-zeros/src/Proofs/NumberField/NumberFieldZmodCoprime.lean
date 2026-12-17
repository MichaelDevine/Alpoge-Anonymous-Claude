module

public import Proofs.Measure.MeasureNumberFieldIdealLe
public import Proofs.ZMod.ZmodCardInjective2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_10207.AuxNs4925.AuxNs3729
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

def aux_sym_9084 : ℕ := ∑ k ∈ Finset.range G.n, (G.q₀ : ℕ) ^ ((2 * G.e - 1) * k)

def aux_sym_3042 : ℕ := 2 * G.e * G.n - G.n

theorem aux_sym_9024 : G.n ≤ 2 * G.e * G.n := by
  have := G.aux_sym_5529
  nlinarith

theorem aux_eq_lem_12254 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    G.aux_sym_246 = (((G.q₀ : ℕ) ^ G.n * aux_sym_9084 G : ℕ) : 𝓞 L) := by
  unfold AuxNs6046.aux_sym_246 AuxNs6046.finsetDef_11 aux_sym_9084
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [hπ, Finset.prod_const, Nat.card_Ico]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have h1 : (2 * G.e - 1) * k = 2 * G.e * k - k := by rw [Nat.sub_mul, one_mul]
  have h2 : k ≤ 2 * G.e * k := by have := G.aux_sym_5529; nlinarith
  rw [h1]
  generalize 2 * G.e * k = A at *
  omega

theorem coprime_lem_10 (hn : 0 < G.n) : Nat.Coprime (aux_sym_9084 G) (G.q₀ : ℕ) := by
  unfold aux_sym_9084
  obtain ⟨n', hn'⟩ : ∃ n', G.n = n' + 1 := ⟨G.n - 1, by omega⟩
  rw [hn', Finset.sum_range_succ', mul_zero, pow_zero]
  have hd : ∀ k ∈ Finset.range n', (G.q₀ : ℕ) ∣ (G.q₀ : ℕ) ^ ((2 * G.e - 1) * (k + 1)) := fun k _ => by
    have : 1 ≤ (2 * G.e - 1) * (k + 1) := by
      have := G.aux_sym_5529
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact dvd_pow_self _ (by omega)
  obtain ⟨Y, hY⟩ := Finset.dvd_sum hd
  rw [hY, add_comm, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem aux_eq_lem_11036 : G.S = (G.q₀ : ℕ) ^ G.n * (G.q₀ : ℕ) ^ aux_sym_3042 G := by
  unfold AuxNs6046.S aux_sym_3042
  rw [← pow_add]
  congr 1
  have := aux_sym_9024 G
  omega

theorem aux_eq_lem_12363 : G.M 0 = (G.q₀ : ℕ) ^ G.n * ((G.q₀ : ℕ) ^ aux_sym_3042 G * G.B₀) := by
  unfold AuxNs6046.M
  rw [Nat.sub_zero, ← mul_assoc, ← pow_add]
  congr 2
  have := aux_sym_9024 G
  unfold aux_sym_3042
  omega

theorem aux_eq_lem_4431 {M' : ℕ} (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') : M' = (G.q₀ : ℕ) ^ aux_sym_3042 G * G.B₀ := by
  have h := (aux_eq_lem_12363 G).symm.trans hM
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos G.q₀.2.pos _) h).symm

def aux_sym_10697 (x : ∀ k : ℕ, aux_sym_8728 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) (d : D) : ℕ :=
  ∑ k ∈ Finset.range G.n, G.s ^ k * (x k d).val

theorem aux_eq_lem_11908 (ω : aux_sym_1797) (d : D) :
    b.repr (AuxNs1072.lam G ω) d = (aux_sym_10697 G (fun k => G.X k ω) d : ℤ) := by
  unfold AuxNs1072.lam aux_sym_10697
  rw [map_sum, Nat.cast_sum]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (G.s : 𝓞 L) ^ k * aux_sym_1850 b (G.X k ω) = ((G.s ^ k : ℕ) : ℤ) • aux_sym_1850 b (G.X k ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_9834]
  push_cast
  ring

theorem zmod_eq_lem_2 (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (j : ℕ) (ω : aux_sym_1797) (d : D) :
    AuxNs1072.top G j ω d = ((aux_sym_10697 G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * aux_sym_9084 G * (G.aux_sym_491 j ω d).val +
      G.S * (G.aux_sym_1100 j ω d).val : ℕ) : ZMod (G.M 0)) := by
  unfold AuxNs1072.top zmodDef_268
  rw [aux_eq_lem_12254 G hπ]
  have e1 : (((G.q₀ : ℕ) ^ G.n * aux_sym_9084 G : ℕ) : 𝓞 L) * aux_sym_1850 b (G.aux_sym_491 j ω) =
      (((G.q₀ : ℕ) ^ G.n * aux_sym_9084 G : ℕ) : ℤ) • aux_sym_1850 b (G.aux_sym_491 j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have e2 : (G.S : 𝓞 L) * aux_sym_1850 b (G.aux_sym_1100 j ω) = ((G.S : ℕ) : ℤ) • aux_sym_1850 b (G.aux_sym_1100 j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e1, e2, map_add, map_add, map_zsmul, map_zsmul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_9834, aux_eq_lem_11908]
  push_cast
  ring

def aux_sym_2158 (x : ∀ k : ℕ, aux_sym_8728 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    aux_sym_8728 D ((G.q₀ : ℕ) ^ G.n) :=
  fun d => (aux_sym_10697 G x d : ZMod ((G.q₀ : ℕ) ^ G.n))

def aux_sym_6769 (M' : ℕ) (x : ∀ k : ℕ, aux_sym_8728 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) : aux_sym_8728 D M' :=
  fun d => ((aux_sym_10697 G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')

def aux_sym_9098 (M' : ℕ) (r : aux_sym_8728 D G.aux_sym_447) (z : aux_sym_8728 D G.B₀) : aux_sym_8728 D M' :=
  fun d => ((aux_sym_9084 G * (r d).val + (G.q₀ : ℕ) ^ aux_sym_3042 G * (z d).val : ℕ) : ZMod M')

theorem zmod_eq_lem_42 (Q B x w : ℕ) :
    (((x % Q + Q * (w % B)) : ℕ) : ZMod (Q * B)) = ((x % Q + Q * w : ℕ) : ZMod (Q * B)) := by
  have hw := Nat.mod_add_div w B
  conv_rhs => rw [← hw]
  push_cast
  rw [show (Q : ZMod (Q * B)) * ((w % B : ℕ) + (B : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B))) =
      (Q : ZMod (Q * B)) * ((w % B : ℕ) : ZMod (Q * B)) + ((Q * B : ℕ) : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B)) by
    push_cast; ring, ZMod.natCast_self, zero_mul, add_zero]

theorem aux_lem_19962 (hn : 0 < G.n) {M' : ℕ} [NeZero M'] (hM' : (G.q₀ : ℕ) ^ aux_sym_3042 G * G.B₀ = M')
    {R : aux_sym_1797 → aux_sym_8728 D G.aux_sym_447} {Z : aux_sym_1797 → aux_sym_8728 D G.B₀} (h : AuxNs2909 (aux_sym_352 R Z)) :
    AuxNs2909 (fun ω => aux_sym_9098 G M' (R ω) (Z ω)) := by
  classical
  obtain ⟨hR, aux_sym_5944, h_step_42381⟩ := aux_sym_3104.mp h
  haveI : NeZero ((G.q₀ : ℕ) ^ aux_sym_3042 G) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  set Q := (G.q₀ : ℕ) ^ aux_sym_3042 G with hQ
  have h_step_45126 := Indep.aux_sym_4519 aux_sym_5944 h_step_42381.symm fun r : aux_sym_8728 D G.aux_sym_447 =>
    Equiv.addRight (fun d => ((aux_sym_9084 G * (r d).val / Q : ℕ) : ZMod G.B₀))
  have hdvd : Q ∣ G.aux_sym_447 := by
    unfold AuxNs6046.aux_sym_447
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by unfold aux_sym_3042; omega)) _
  have hcop : Nat.Coprime (aux_sym_9084 G) Q := (coprime_lem_10 G hn).pow_right _
  let u : (ZMod Q)ˣ := ZMod.unitOfCoprime (aux_sym_9084 G) hcop
  let φ : aux_sym_8728 D G.aux_sym_447 →+ aux_sym_8728 D Q :=
    { toFun := fun r d => (aux_sym_9084 G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (r d)
      map_zero' := by funext d; simp
      map_add' := fun r r' => by funext d; simp only [Pi.add_apply, map_add, mul_add] }
  have h_step_22458 : Function.Surjective φ := by
    intro y
    have hs : Function.Surjective (ZMod.castHom hdvd (ZMod Q)) := ZMod.ringHom_surjective _
    refine ⟨fun d => (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose, funext fun d => ?_⟩
    show (aux_sym_9084 G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose = y d
    rw [(hs _).choose_spec, ← mul_assoc]
    have hu : (u : ZMod Q) = (aux_sym_9084 G : ZMod Q) := ZMod.coe_unitOfCoprime _ _
    rw [← hu, Units.mul_inv, one_mul]
  have hlo : AuxNs2909 (fun ω => φ (R ω)) := hR.comp (aux_lem_30302 φ h_step_22458)
  have hind : Indep (fun ω => φ (R ω)) (fun ω => Equiv.addRight
      (fun d => ((aux_sym_9084 G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) :=
    h_step_45126.2.symm.mono (fun ω ω' e => congrArg φ e) (aux_sym_1069.aux_lem_22342 _)
  have h_step_16059 := aux_sym_3104.mpr ⟨hlo, h_step_45126.1, hind⟩
  have hu := aux_sym_1069.aux_lem_17925 h_step_16059 (AuxNs1938.zmodDef_87 Q G.B₀ M' hM')
  have heq : (fun ω => aux_sym_9098 G M' (R ω) (Z ω)) = fun ω => AuxNs1938.zmodDef_87 Q G.B₀ M' hM'
      (φ (R ω), Equiv.addRight (fun d => ((aux_sym_9084 G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) := by
    funext ω
    funext d
    rw [AuxNs1938.zmod_eq_lem_221]
    dsimp only
    have h1 : φ (R ω) d = ((aux_sym_9084 G * (R ω d).val : ℕ) : ZMod Q) := by
      show (aux_sym_9084 G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (R ω d) = _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      push_cast
      ring
    have h2 : (Equiv.addRight (fun d => ((aux_sym_9084 G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) d =
        (((Z ω d).val + aux_sym_9084 G * (R ω d).val / Q : ℕ) : ZMod G.B₀) := by
      simp only [Equiv.coe_addRight, Pi.add_apply]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
    unfold aux_sym_9098
    subst hM'
    rw [zmod_eq_lem_42]
    simp only [← hQ]
    congr 1
    have h := Nat.mod_add_div (aux_sym_9084 G * (R ω d).val) Q
    zify at h ⊢
    linear_combination -h
  rw [heq]
  exact hu

theorem aux_lem_31257 (k : ℕ) (hk : k < G.n) : (G.q₀ : ℕ) ^ G.n ∣ G.s ^ k * G.aux_sym_10933 k := by
  unfold AuxNs6046.s AuxNs6046.aux_sym_10933
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  apply Dvd.dvd.mul_right
  apply pow_dvd_pow
  have he := G.aux_sym_5529
  have h1 : 2 * G.e * k + 2 * G.e * (G.n - k - 1) = 2 * G.e * (G.n - 1) := by
    rw [← mul_add]
    congr 1
    omega
  have h3 : 2 * (G.n - 1) ≤ 2 * G.e * (G.n - 1) := by nlinarith
  generalize 2 * G.e * k = A at h1 ⊢
  generalize 2 * G.e * (G.n - k - 1) = B at h1 ⊢
  generalize 2 * G.e * (G.n - 1) = C at h1 h3
  omega

def aux_sym_2133 (x : ∀ k : Fin G.n, aux_sym_8728 D (G.aux_sym_10933 k)) (d : D) : ℕ := ∑ k : Fin G.n, G.s ^ (k : ℕ) * (x k d).val

def auxDef_779 : (∀ k : Fin G.n, aux_sym_8728 D (G.aux_sym_10933 k)) →+
    aux_sym_8728 D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, aux_sym_8728 D (G.aux_sym_10933 k.1)) where
  toFun x := (fun d => (aux_sym_2133 G x d : ZMod ((G.q₀ : ℕ) ^ G.n)), fun k => x k.1)
  map_zero' := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp [aux_sym_2133]
  map_add' x y := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp only [aux_sym_2133, Pi.add_apply, Prod.fst_add]
    rw [← Nat.cast_add, ← Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ZMod.val_add]
    have hz : ((G.s ^ (k : ℕ) * G.aux_sym_10933 k : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (aux_lem_31257 G k k.2)
    have aux_sym_6716 : ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.aux_sym_10933 k) +
        G.s ^ (k : ℕ) * G.aux_sym_10933 k * (((x k d).val + (y k d).val) / G.aux_sym_10933 k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.aux_sym_10933 k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
      rw [Nat.cast_add, Nat.cast_mul (G.s ^ (k : ℕ) * G.aux_sym_10933 k), hz, zero_mul, add_zero]
    have aux_sym_7381 : G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.aux_sym_10933 k) +
        G.s ^ (k : ℕ) * G.aux_sym_10933 k * (((x k d).val + (y k d).val) / G.aux_sym_10933 k) =
        G.s ^ (k : ℕ) * (x k d).val + G.s ^ (k : ℕ) * (y k d).val := by
      rw [mul_assoc, ← mul_add, Nat.mod_add_div, mul_add]
    rw [← aux_sym_6716, aux_sym_7381, Nat.cast_add]

theorem aux_surjective_lem_59 (hn : 0 < G.n) : Function.Surjective (auxDef_779 G) := by
  classical
  haveI : NeZero ((G.q₀ : ℕ) ^ G.n) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  rintro ⟨e, aux_sym_9032⟩
  let i0 : Fin G.n := ⟨0, hn⟩
  let aux_sym_5108 : aux_sym_8728 D ((G.q₀ : ℕ) ^ G.n) := fun d => ∑ k ∈ Finset.univ.erase i0,
    (if h : 1 ≤ k.1 then ((G.s ^ (k : ℕ) * (aux_sym_9032 ⟨k, h⟩ d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) else 0)
  let x : ∀ k : Fin G.n, aux_sym_8728 D (G.aux_sym_10933 k) := fun k =>
    if h : 1 ≤ k.1 then aux_sym_9032 ⟨k, h⟩ else fun d => (((e d - aux_sym_5108 d).val : ℕ) : ZMod (G.aux_sym_10933 k))
  refine ⟨x, Prod.ext (funext fun d => ?_) (funext fun aux_sym_2730 => ?_)⟩
  · show ((aux_sym_2133 G x d : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d
    unfold aux_sym_2133
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : ((G.s ^ (i0 : ℕ) * (x i0 d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d - aux_sym_5108 d := by
      have hx0 : x i0 = fun d => (((e d - aux_sym_5108 d).val : ℕ) : ZMod (G.aux_sym_10933 i0)) := dif_neg (by simp [i0])
      rw [hx0]
      have hlt : (e d - aux_sym_5108 d).val < G.aux_sym_10933 i0 := lt_of_lt_of_le (ZMod.val_lt _)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (by simpa [i0] using aux_lem_31257 G 0 hn))
      simp only [i0, pow_zero, one_mul]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
    have hr : ∑ k ∈ Finset.univ.erase i0, ((G.s ^ (k : ℕ) * (x k d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        aux_sym_5108 d := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have h_step_28776 : 1 ≤ k.1 := by
        have aux_sym_8036 : k ≠ i0 := Finset.ne_of_mem_erase hk
        by_contra h
        apply aux_sym_8036
        ext
        simp only [i0]
        omega
      simp only [x, dif_pos h_step_28776]
    rw [h0, hr, sub_add_cancel]
  · show x aux_sym_2730.1 = aux_sym_9032 aux_sym_2730
    simp only [x, dif_pos aux_sym_2730.2]

theorem aux_eq_lem_4632 (ω : aux_sym_1797) (d : D) : aux_sym_10697 G (fun k => G.X k ω) d = aux_sym_2133 G (fun k => G.X k ω) d :=
  (Fin.sum_univ_eq_sum_range (fun k => G.s ^ k * (G.X k ω d).val) G.n).symm

end aux_sym_10207.AuxNs4925.AuxNs3729
