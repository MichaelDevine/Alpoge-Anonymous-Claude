module
public import Proofs.NumberField.NumberFieldFinsetSumDefs

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace AuxNs6046
namespace NumberFieldZmodNs3
variable {b : Module.Basis D ℤ (𝓞 L)}

theorem aux_eq_lem_582 (s : ℕ) (t : 𝓞 L) (j : D) : b.repr ((s : 𝓞 L) * t) j = s * b.repr t j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem aux_eq_lem_3075 (f : D → ℤ) (j : D) : b.repr (b.equivFun.symm f) j = f j := by
  simpa [Module.Basis.equivFun_apply] using congrFun (b.equivFun.apply_symm_apply f) j

theorem aux_eq_lem_8409 {q : ℕ} [NeZero q] {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) :
    aux_sym_1850 b (zmodDef_268 b q t) = t := by
  apply b.repr.injective
  ext j
  rw [aux_eq_lem_9834 b]
  simp only [zmodDef_268]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem zmod_eq_lem_17 {q m : ℕ} (x : aux_sym_8728 D q) (j : D) :
    zmodDef_268 b m (aux_sym_1850 b x) j = (((x j).val : ℕ) : ZMod m) := by
  simp only [zmodDef_268]
  rw [aux_eq_lem_9834 b, Int.cast_natCast]

variable {c : ℝ} (G : AuxNs6046 b c)

theorem aux_eq_lem_16287 (ω : aux_sym_1797) : G.aux_sym_7269 G.n ω = aux_sym_1850 b (G.Z ω) := by
  simp [AuxNs6046.aux_sym_7269, AuxNs6046.auxDef_10203]

theorem aux_eq_lem_11650 {k : ℕ} (hk : k < G.n) (ω : aux_sym_1797) :
    G.aux_sym_7269 k ω = aux_sym_1850 b (zmodDef_268 b (G.M k) (aux_sym_1850 b (G.X k ω) + (G.s : 𝓞 L) * G.aux_sym_7269 (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [AuxNs6046.aux_sym_7269, h, AuxNs6046.auxDef_10203]
  rw [h']

theorem aux_eq_lem_4023 (top : aux_sym_1797 → 𝓞 L) : G.small top G.n = top := by
  simp [AuxNs6046.small, AuxNs6046.auxDef_10113]

theorem aux_lem_434 (top : aux_sym_1797 → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : aux_sym_1797) :
    G.small top k ω = aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 k) (aux_sym_1850 b (G.X k ω) + G.π k * G.small top (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [AuxNs6046.small, h, AuxNs6046.auxDef_10113]
  rw [h']

theorem aux_eq_lem_6167 : G.M G.n = G.B₀ := by
  simp [AuxNs6046.M]

theorem aux_eq_lem_11205 {k : ℕ} (hk : k < G.n) : G.M k = G.s * G.M (k + 1) := by
  simp only [AuxNs6046.M, AuxNs6046.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k = G.n - (k + 1) + 1 := by omega
  rw [this]
  ring_nf

theorem aux_eq_lem_1090 (k : ℕ) : G.aux_sym_10933 k = G.u * G.M (k + 1) := by
  simp only [AuxNs6046.aux_sym_10933, AuxNs6046.M, AuxNs6046.u]
  rw [← mul_assoc, ← pow_add, Nat.sub_sub]

theorem aux_eq_lem_9075 {k : ℕ} (hk : k + 1 < G.n) : G.aux_sym_10933 k = G.s * G.aux_sym_10933 (k + 1) := by
  simp only [AuxNs6046.aux_sym_10933, AuxNs6046.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k - 1 = G.n - (k + 1) - 1 + 1 := by omega
  rw [this]
  ring_nf

theorem aux_eq_lem_7057 {k : ℕ} (hk : k + 1 = G.n) : G.aux_sym_10933 k = G.u * G.B₀ := by
  simp only [AuxNs6046.aux_sym_10933, AuxNs6046.u]
  rw [show G.n - k - 1 = 0 by omega]
  simp

theorem aux_eq_lem_15611 : G.s = G.u * G.u := by
  simp only [AuxNs6046.s, AuxNs6046.u]
  ring

theorem aux_lem_27207 (k : ℕ) : G.u ∣ G.M k := Dvd.dvd.mul_left G.fld_2047 _

theorem aux_lem_958 (k : ℕ) : G.s ∣ G.aux_sym_10933 k := by
  rw [aux_eq_lem_1090 G k, aux_eq_lem_15611 G]
  exact mul_dvd_mul_left _ (aux_lem_27207 G _)

theorem aux_lt_lem_293 : 0 < G.u := pow_pos G.q₀.2.pos _

theorem aux_lt_lem_736 : 0 < G.s := pow_pos G.q₀.2.pos _

theorem aux_le_lem_624 {k : ℕ} (hk : k ≤ G.n) (ω : aux_sym_1797) (j : D) :
    0 ≤ b.repr (G.aux_sym_7269 k ω) j ∧ b.repr (G.aux_sym_7269 k ω) j < G.M k := by
  rcases Nat.lt_or_ge k G.n with h | h
  · rw [aux_eq_lem_11650 G h ω, aux_eq_lem_9834 b]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = G.n := le_antisymm hk h
    subst hk'
    rw [aux_eq_lem_16287 G ω, aux_eq_lem_9834 b, aux_eq_lem_6167 G]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem aux_eq_lem_12816 {k : ℕ} (hk : k ≤ G.n) (ω : aux_sym_1797) : aux_sym_1850 b (zmodDef_268 b (G.M k) (G.aux_sym_7269 k ω)) = G.aux_sym_7269 k ω :=
  aux_eq_lem_8409 fun j => aux_le_lem_624 G hk ω j

theorem aux_eq_lem_15908 {k : ℕ} (hk : k ≤ G.n) (ω : aux_sym_1797) (j : D) :
    b.repr (G.aux_sym_7269 k ω) j = ((zmodDef_268 b (G.M k) (G.aux_sym_7269 k ω) j).val : ℤ) := by
  conv_lhs => rw [← aux_eq_lem_12816 G hk ω]
  rw [aux_eq_lem_9834 b]

theorem aux_le_lem_7787 (top : aux_sym_1797 → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : aux_sym_1797) (j : D) :
    0 ≤ b.repr (G.small top k ω) j ∧ b.repr (G.small top k ω) j < G.aux_sym_10933 k := by
  rw [aux_lem_434 G top hk ω, aux_eq_lem_9834 b]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem aux_eq_lem_1016 {j : ℕ} (hj : j ≤ G.n) {ω ω' : aux_sym_1797}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (aux_sym_5944 : G.Z ω = G.Z ω') :
    G.auxDef_10203 j ω = G.auxDef_10203 j ω' := by
  induction j with
  | zero => simp [AuxNs6046.auxDef_10203, aux_sym_5944]
  | succ j ih =>
    simp only [AuxNs6046.auxDef_10203]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem aux_eq_lem_14075 (top : aux_sym_1797 → 𝓞 L) {j : ℕ} (hj : j ≤ G.n) {ω ω' : aux_sym_1797}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (ht : top ω = top ω') :
    G.auxDef_10113 top j ω = G.auxDef_10113 top j ω' := by
  induction j with
  | zero => simp [AuxNs6046.auxDef_10113, ht]
  | succ j ih =>
    simp only [AuxNs6046.auxDef_10113]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem aux_le_lem_1702 {k : ℕ} (hk : k ≤ G.n) :
    auxDef_10189 (G.aux_sym_7269 k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  exact aux_eq_lem_1016 G (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem aux_le_lem_1855 (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    auxDef_10189 (G.small (G.aux_sym_6888 c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hR : G.R ω = G.R ω' := congrArg Prod.snd h
  refine aux_eq_lem_14075 G _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [AuxNs6046.aux_sym_6888, hR]

def auxDef_11736 {k : ℕ} (hk : k < G.n) :=
  fun ω : aux_sym_1797 => ((fun j : {j : Fin G.n // j ≠ ⟨k, hk⟩} => G.X j ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω))

theorem aux_lem_15311 {k : ℕ} (hk : k < G.n) : AuxNs2909 (aux_sym_352 (G.X k) (auxDef_11736 G hk)) := by
  have h := aux_sym_1069.aux_lem_17925 G.aux_sym_4795
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n) fun j : Fin G.n =>
      aux_sym_8728 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (j : ℕ) - 1)) * G.B₀)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem aux_lem_26675 {k : ℕ} (hk : k < G.n) : AuxNs2909 (G.X k) := (aux_sym_3104.1 (aux_lem_15311 G hk)).1

theorem aux_lem_16999 {k : ℕ} (hk : k < G.n) : Indep (G.X k) (auxDef_11736 G hk) :=
  (aux_sym_3104.1 (aux_lem_15311 G hk)).2.2

theorem aux_lem_3392 : AuxNs2909 G.Z :=
  aux_sym_1069.aux_sym_9113 (aux_sym_3104.1 G.aux_sym_4795).2.1

theorem aux_lem_23949 : AuxNs2909 G.R :=
  aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 (aux_sym_3104.1 G.aux_sym_4795).2.1)

theorem aux_lem_5839 {Γ Δ Θ : Type} {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {C : aux_sym_1797 → Θ} (h : auxDef_10189 A B) (h' : auxDef_10189 B C) :
    auxDef_10189 A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem aux_le_lem_865 {k : ℕ} (hk : k < G.n) :
    auxDef_10189 (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.Z ω)) (auxDef_11736 G hk) := by
  intro ω ω' h
  simp only [auxDef_11736, Prod.mk.injEq] at h
  obtain ⟨hX, aux_sym_5944, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) aux_sym_5944
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem aux_le_lem_777 {k : ℕ} (hk : k < G.n) :
    auxDef_10189 (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.R ω)) (auxDef_11736 G hk) := by
  intro ω ω' h
  simp only [auxDef_11736, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem aux_lem_15121 {k : ℕ} (hk : k < G.n) :
    Indep (G.X k) (fun ω => zmodDef_268 b (G.M (k + 1)) (G.aux_sym_7269 (k + 1) ω)) :=
  (aux_lem_16999 G hk).mono (aux_sym_1069.aux_lem_22342 _)
    (aux_lem_5839 (aux_sym_1069.aux_lem_24822 (G.aux_sym_7269 (k + 1)) (zmodDef_268 b (G.M (k + 1))))
      (aux_lem_5839 (aux_le_lem_1702 G (by omega)) (aux_le_lem_865 G hk)))

theorem aux_lem_14304 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) : Indep (G.X k) (G.small (G.aux_sym_6888 c₀) (k + 1)) :=
  (aux_lem_16999 G hk).mono (aux_sym_1069.aux_lem_22342 _)
    (aux_lem_5839 (aux_le_lem_1855 G c₀ (by omega)) (aux_le_lem_777 G hk))

end NumberFieldZmodNs3
end AuxNs6046
end aux_sym_9833.Field
