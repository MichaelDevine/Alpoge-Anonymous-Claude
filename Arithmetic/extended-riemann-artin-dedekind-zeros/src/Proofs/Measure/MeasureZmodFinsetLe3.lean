module
public import Proofs.ZMod.ZmodDefs
public import Proofs.ZMod.ZmodFinsetSumLe
public import Proofs.ZMod.ZmodFinsetCard30

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs1641
variable (L : AuxNs1641)

theorem aux_le_lem_5622 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact MeasureTheory.measureReal_mono fun ω hω => h ω hω

theorem sum_le_lem_174 (s : Finset ℕ) (A : ℕ → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, aux_sym_297 (A k) := by
  unfold aux_sym_297
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem aux_eq_lem_10042 (a : ℤ) {c d : ℤ} (hc : 0 < c) (hd : 0 < d) : a % (c * d) / c = a / c % d := by
  conv_rhs => rw [← Int.mul_ediv_add_emod a (c * d)]
  rw [show c * d * (a / (c * d)) + a % (c * d) = a % (c * d) + c * (d * (a / (c * d))) by ring,
    Int.add_mul_ediv_left _ _ hc.ne', Int.add_mul_emod_self_left]
  have h0 : 0 ≤ a % (c * d) / c := Int.ediv_nonneg (Int.emod_nonneg _ (mul_pos hc hd).ne') hc.le
  have h1 : a % (c * d) / c < d := by
    apply Int.ediv_lt_of_lt_mul hc
    have := Int.emod_lt_of_pos a (mul_pos hc hd)
    linarith [mul_comm c d]
  exact (Int.emod_eq_of_lt h0 h1).symm

theorem aux_lem_3381 {j : ℕ} (hj : j < L.N) : ∃ g : auxDef_4947,
    (∀ k < L.n, aux_decl_574 g (L.X k) = aux_sym_76 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 (L.aux_sym_491 j) ω)) ∧
      aux_decl_574 g L.Z = L.aux_sym_1100 j := by
  let V' : aux_sym_1797 → L.aux_sym_4547 × L.zmodDef_121 := fun ω =>
    ((fun k : Fin L.n => aux_sym_76 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 (L.aux_sym_491 j) ω) ω), L.aux_sym_1100 j ω)
  have hV := L.aux_lem_11883
  have hV' : AuxNs2909 V' := by
    obtain ⟨hE, -, hi⟩ := aux_sym_3104.mp (L.aux_lem_19379 hj)
    have := (Indep.aux_sym_4519 hE hi fun r : L.zmodDef_42 => Equiv.addRight
      ((fun k : Fin L.n => (((L.q₀ : ℤ) ^ (L.n - k) * (r.val : ℤ) : ℤ) :
        ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))), (0 : L.zmodDef_121))).1
    convert this using 1
    funext ω
    refine Prod.ext ?_ ?_
    · rfl
    · exact (add_zero _).symm
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (aux_sym_1069.aux_lem_22646 hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

def V (j k : ℕ) : aux_sym_1797 → ℤ := fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 (L.aux_sym_491 j) ω

theorem aux_eq_lem_15611 : (L.s : ℤ) = (L.aux_sym_251 : ℤ) * (L.q₀ : ℤ) := by
  have := L.aux_sym_8662
  simp only [s, aux_sym_251]
  push_cast
  rw [← pow_succ]
  congr 1
  omega

theorem aux_eq_lem_8193 {k : ℕ} (hk : k ≤ L.n) :
    (L.s : ℤ) ^ k * (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) ^ L.n * (L.aux_sym_251 : ℤ) ^ k := by
  rw [L.aux_eq_lem_15611, mul_pow, mul_assoc, ← pow_add, show k + (L.n - k) = L.n by omega]
  ring

theorem aux_eq_lem_1707 : (L.M 0 : ℤ) = (L.q₀ : ℤ) ^ L.n * (L.AuxNs3418 : ℤ) := by
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.aux_sym_8662; omega)
  have he : 2 * L.b * (L.n - 0) + L.b₀ = L.n + (2 * L.b * L.n + L.b₀ - L.n) := by
    rw [Nat.sub_zero]
    omega
  simp only [M, AuxNs3418]
  rw [he, pow_add]
  push_cast
  ring

theorem aux_sym_155 {j : ℕ} {g : auxDef_4947} (hg : (∀ k < L.n, aux_decl_574 g (L.X k) = aux_sym_76 (L.X k) (L.V j k)) ∧ aux_decl_574 g L.Z = L.aux_sym_1100 j)
    (ω : aux_sym_1797) (hω : ∀ k ∈ Finset.range L.n, aux_sym_1850 (aux_sym_76 (L.X k) (L.V j k)) ω = aux_sym_1850 (L.X k) ω + L.V j k ω) :
    aux_decl_574 g (fun ω => L.aux_sym_7269 0 ω / (L.q₀ : ℤ) ^ L.n) ω = aux_sym_1850 (L.aux_sym_3093 j) ω := by
  have aux_sym_2439 : (0 : ℤ) < (L.q₀ : ℤ) := by exact_mod_cast L.q₀.2.pos
  have hX : ∀ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * aux_sym_1850 (L.X k) (g.1.symm ω) =
      (L.s : ℤ) ^ k * aux_sym_1850 (L.X k) ω + (L.q₀ : ℤ) ^ L.n * ((L.aux_sym_251 : ℤ) ^ k * aux_sym_1850 (L.aux_sym_491 j) ω) := by
    intro k hk
    have h1 := congrFun (hg.1 k (Finset.mem_range.mp hk)) ω
    have h2 : aux_sym_1850 (L.X k) (g.1.symm ω) = aux_sym_1850 (aux_sym_76 (L.X k) (L.V j k)) ω := by
      simp only [aux_sym_1850]
      rw [← h1]
      rfl
    rw [h2, hω k hk]
    simp only [V]
    rw [mul_add, ← mul_assoc, L.aux_eq_lem_8193 (Finset.mem_range.mp hk).le]
    ring
  have aux_sym_5944 : aux_sym_1850 L.Z (g.1.symm ω) = aux_sym_1850 (L.aux_sym_1100 j) ω := by
    have h1 := congrFun hg.2 ω
    simp only [aux_sym_1850]
    rw [← h1]
    rfl
  show L.aux_sym_7269 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n = _
  have hsum : ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * aux_sym_1850 (L.X k) (g.1.symm ω) +
      (L.s : ℤ) ^ L.n * aux_sym_1850 L.Z (g.1.symm ω) =
      ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * aux_sym_1850 (L.X k) ω +
        (L.q₀ : ℤ) ^ L.n * (L.ρ * aux_sym_1850 (L.aux_sym_491 j) ω + (L.aux_sym_251 : ℤ) ^ L.n * aux_sym_1850 (L.aux_sym_1100 j) ω) := by
    rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, aux_sym_5944]
    have hs := L.aux_eq_lem_8193 (le_refl L.n)
    rw [Nat.sub_self, pow_zero, mul_one] at hs
    rw [hs]
    simp only [ρ]
    ring
  set W := ∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * aux_sym_1850 (L.X k) ω with h_step_33335
  have h_step_26236 : (0 : ℤ) < (L.AuxNs3418 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L.AuxNs3418)
  have lhs : L.aux_sym_7269 0 (g.1.symm ω) / (L.q₀ : ℤ) ^ L.n =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * aux_sym_1850 (L.aux_sym_491 j) ω + (L.aux_sym_251 : ℤ) ^ L.n * aux_sym_1850 (L.aux_sym_1100 j) ω)) % (L.AuxNs3418 : ℤ) := by
    rw [L.finset_sum_eq_lem_124, hsum, L.aux_eq_lem_1707, aux_eq_lem_10042 _ (pow_pos aux_sym_2439 _) h_step_26236,
      Int.add_mul_ediv_left _ _ (pow_pos aux_sym_2439 _).ne']
  have hW : L.aux_sym_4462 (L.aux_sym_1042 ω) = W / (L.q₀ : ℤ) ^ L.n := by
    unfold aux_sym_4462
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (L.s : ℤ) ^ i * aux_sym_1850 (L.X i) ω) L.n
  have rhs : aux_sym_1850 (L.aux_sym_3093 j) ω =
      (W / (L.q₀ : ℤ) ^ L.n + (L.ρ * aux_sym_1850 (L.aux_sym_491 j) ω + (L.aux_sym_251 : ℤ) ^ L.n * aux_sym_1850 (L.aux_sym_1100 j) ω)) % (L.AuxNs3418 : ℤ) := by
    show (((L.aux_sym_3093 j ω).val : ℕ) : ℤ) = _
    rw [show L.aux_sym_3093 j ω = ((L.aux_sym_4462 (L.aux_sym_1042 ω) + L.ρ * aux_sym_1850 (L.aux_sym_491 j) ω + (L.aux_sym_251 : ℤ) ^ L.n * aux_sym_1850 (L.aux_sym_1100 j) ω : ℤ) :
      ZMod L.AuxNs3418) from rfl, ZMod.val_intCast, hW, add_assoc]
  exact lhs.trans rhs.symm

theorem aux_le_lem_10660 {j k : ℕ} (hj : j < L.N) (hk : k < L.n) :
    aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 (L.X k) (L.V j k)) ω ≠ aux_sym_1850 (L.X k) ω + L.V j k ω) ≤ 1 / (L.u : ℝ) := by
  obtain ⟨h_step_10031, -, hi⟩ := aux_sym_3104.mp L.aux_lem_5610
  have hU : AuxNs2909 (L.X k) := (aux_iff_lem_1763.mp h_step_10031).1 ⟨k, hk⟩
  have hI : Indep (L.X k) (L.V j k) := hi.mono (fun ω ω' h => congrFun h ⟨k, hk⟩) fun ω ω' h => by
    have := congrFun h ⟨j, hj⟩
    simp only [aux_sym_9729, Prod.mk.injEq] at this
    simp only [V, aux_sym_1850, this.1]
  have aux_sym_1386 : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  have h_step_27044 : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) := by linarith
  have hb : ∀ ω, |((L.V j k ω : ℤ) : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) ^ (L.n - k) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
    intro ω
    have h := le_of_zmod_lem_38 (L.aux_sym_491 j) ω
    have h0 : (0 : ℝ) ≤ (aux_sym_1850 (L.aux_sym_491 j) ω : ℝ) := by exact_mod_cast h.1
    have h1 : (aux_sym_1850 (L.aux_sym_491 j) ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by exact_mod_cast h.2.le
    simp only [V]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg h_step_27044.le _) h0)]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg h_step_27044.le _)
  refine (aux_le_lem_4354 hU hI hb).trans ?_
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by have := L.aux_sym_8662; omega)
  have h3 := L.fld_2715
  rw [div_le_div_iff₀ (by push_cast; exact pow_pos h_step_27044 _) (by push_cast; exact pow_pos h_step_27044 _), one_mul]
  push_cast
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ aux_sym_1386 (by omega)

theorem aux_le_lem_10297 {j : ℕ} (hj : j < L.N) {g : auxDef_4947}
    (hg : (∀ k < L.n, aux_decl_574 g (L.X k) = aux_sym_76 (L.X k) (L.V j k)) ∧ aux_decl_574 g L.Z = L.aux_sym_1100 j) :
    aux_sym_297 (fun ω => aux_decl_574 g (fun ω => L.aux_sym_7269 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ aux_sym_1850 (L.aux_sym_3093 j) ω) ≤
      ((L.n : ℝ) + 2) / L.u := by
  have h1 : aux_sym_297 (fun ω => aux_decl_574 g (fun ω => L.aux_sym_7269 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ aux_sym_1850 (L.aux_sym_3093 j) ω) ≤
      aux_sym_297 (fun ω => ∃ k ∈ Finset.range L.n, aux_sym_1850 (aux_sym_76 (L.X k) (L.V j k)) ω ≠ aux_sym_1850 (L.X k) ω + L.V j k ω) := by
    refine aux_le_lem_5622 fun ω aux_sym_8036 => ?_
    by_contra hno
    push_neg at hno
    exact aux_sym_8036 (L.aux_sym_155 hg ω hno)
  refine h1.trans ((sum_le_lem_174 _ _).trans ?_)
  calc ∑ k ∈ Finset.range L.n, aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 (L.X k) (L.V j k)) ω ≠ aux_sym_1850 (L.X k) ω + L.V j k ω)
      ≤ ∑ _k ∈ Finset.range L.n, 1 / (L.u : ℝ) :=
        Finset.sum_le_sum fun k hk => L.aux_le_lem_10660 hj (Finset.mem_range.mp hk)
    _ = (L.n : ℝ) / L.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((L.n : ℝ) + 2) / L.u := by gcongr <;> linarith

theorem aux_lem_8330 : ∃ (g : ℕ → auxDef_4947) (Y : ℕ → aux_sym_1797 → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n))),
    (∀ j < L.N, (∀ k < L.n, aux_decl_574 (g j) (L.X k) =
        aux_sym_76 (L.X k) (fun ω => (L.q₀ : ℤ) ^ (L.n - k) * aux_sym_1850 (L.aux_sym_491 j) ω)) ∧ aux_decl_574 (g j) L.Z = L.aux_sym_1100 j) ∧
      AuxNs2909 (fun ω (j : Fin L.N) => Y j ω) ∧
      ∀ j < L.N, aux_sym_297 (fun ω => aux_decl_574 (g j) (fun ω => L.aux_sym_7269 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ aux_sym_1850 (Y j) ω) ≤
        ((L.n : ℝ) + 2) / L.u := by
  have hg : ∀ j : ℕ, ∃ g : auxDef_4947, j < L.N →
      (∀ k < L.n, aux_decl_574 g (L.X k) = aux_sym_76 (L.X k) (L.V j k)) ∧ aux_decl_574 g L.Z = L.aux_sym_1100 j := by
    intro j
    by_cases hj : j < L.N
    · obtain ⟨g, hg⟩ := L.aux_lem_3381 hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  exact ⟨g, L.aux_sym_3093, fun j hj => hg j hj, L.aux_lem_26573, fun j hj => L.aux_le_lem_10297 hj (hg j hj)⟩

end AuxNs1641
end aux_sym_9833
