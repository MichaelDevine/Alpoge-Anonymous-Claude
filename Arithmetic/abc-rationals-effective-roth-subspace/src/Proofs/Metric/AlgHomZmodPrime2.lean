import Proofs.Metric.ZmodPrimeDist9
import Proofs.Measure.MeasurableMeasureIntegrable16

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs6703

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ}

def aux_sym_313 {N : ℕ} (E : aux_sym_1797 → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : aux_sym_1797 → T → ZMod N :=
  fun ω b => E ω b

theorem aux_lem_4968 {N : ℕ} [NeZero N] {Δ : Type} {E : aux_sym_1797 → Fin (n + 1) → ZMod N} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E)
    (h_step_26938 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (aux_sym_352 (aux_sym_313 E T) Z) :=
  aux_lem_14674 (AuxNs2909.aux_lem_20109 (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h => hb (h ▸ t.2))
    (h_step_26938.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e) fun _ _ e => e)

theorem of_zmod_lem_2 {N : ℕ} [NeZero N] {E : aux_sym_1797 → Fin (n + 1) → ZMod N} (hE : AuxNs2909 E) (i : Fin n) (v : ℤ) :
    AuxNs2909 (aux_decl_979 E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (aux_lem_30302 f hf)

variable {l : ℝ≥0} {η : ℝ} {D : AuxNs413 W}

theorem aux_lem_31904 (L : AuxNs896 D η l) (aux_sym_5649 : aux_sym_1256.aux_sym_5591 p η l) {j : ℕ} (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 E) : AuxNs3846 (aux_sym_2232 η l • (L.G j).up n E) ∧ aux_sym_34 E (aux_sym_2232 η l • (L.G j).up n E) :=
  have h := ((L.good j).zmod_lt_lem_8 aux_sym_5649 hj).1
  ⟨(h.aux_sym_3123 E hE).smul _, of_nnreal_lem_478 (h.eqv.aux_sym_35 hE) _⟩

theorem nnreal_of_zmod_finset_lem_2 (h_step_40281 : primeFinsetDef_18) (h_step_30679 : zmodPrimeNnrealDef_2) (L : AuxNs896 D η l) {k : ℕ} {c : Fin k → ℤ}
    {E : aux_sym_1797 → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : aux_sym_1797 → Δ} {y : Fin k → W.M.F} (J : Fin n → W.M.F)
    (aux_sym_5952 : ∀ a, J a = aux_sym_2232 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc) (aux_sym_5649 : aux_sym_1256.aux_sym_5591 p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : AuxNs2909 E) (h_step_26938 : Indep E Z) (hy : ∀ v, aux_sym_34 Z (y v))
    (T : Finset (Fin n)) : aux_sym_5944 p c (fun v => aux_sym_4518 T J ⊞₂ y v) 0 = (k : ℝ≥0) • aux_sym_4518 T J ⊞₂ aux_sym_5944 p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), AuxNs2909 fun ω => E ω b := fun b => AuxNs2909.aux_sym_62 (E := fun α ω => E ω α) hE b
  have h_step_45809 : ∀ a, AuxNs3846 (J a) ∧ aux_sym_34 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [aux_sym_5952]; exact aux_lem_31904 L aux_sym_5649 (Nat.sub_le n a) (hunif _)
  have hind : AuxNs2970 fun a (ω : aux_sym_1797) => E ω (Fin.castSucc a) :=
    (aux_iff_lem_1763.1 (AuxNs2909.aux_sym_89 (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [aux_sym_4518]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (aux_sym_352 (aux_sym_313 E (T.image Fin.castSucc)) Z) :=
      aux_lem_4968 hE h_step_26938 (by simpa [Fin.castSucc_inj] using ha)
    have hT : aux_sym_34 (aux_sym_352 (aux_sym_313 E (T.image Fin.castSucc)) Z) (aux_sym_4518 T J) := (aux_lem_5172 _).1.aux_sym_4518 fun b hb =>
      (h_step_45809 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, aux_sym_34 (aux_sym_352 (aux_sym_313 E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : aux_sym_34 (aux_sym_352 (aux_sym_313 E (T.image Fin.castSucc)) Z) (aux_sym_5944 p c y 0) := of_zmod_lem_33 hc' hy' 0
    rw [h_step_40281 hind (fun b => h_step_45809 b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (dist_eq_lem_62 hi (h_step_45809 a).1 (h_step_45809 a).2 hT (hy' v)).2.symm]
    rw [aux_sym_5952 a, h_step_30679 L aux_sym_5649 (Nat.sub_le n a) hc (hunif _) hi (fun v => aux_sym_459 hT (hy' v)) _ 0, ih, aux_sym_7451,
      mul_smul, ← aux_sym_5952 a]
    exact (dist_eq_lem_62 hi ((h_step_45809 a).1.smul k) (of_nnreal_lem_478 (h_step_45809 a).2 k) (of_nnreal_lem_478 hT k) hH).2

end AuxNs6703

open AuxNs6703 in
theorem aux_lem_2124 (h_step_40281 : primeFinsetDef_18) (h_step_30679 : zmodPrimeNnrealDef_2) (h_step_31095 : zmodPrimeDistDef) : AuxNs6703 := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i aux_sym_5649 ht hη hk hlk hc hE h_step_26938 hy
  have hunif : ∀ b : Fin (n + 1), AuxNs2909 fun ω => E ω b := fun b => AuxNs2909.aux_sym_62 (E := fun α ω => E ω α) hE b
  have aux_sym_7472 := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e => ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (aux_sym_352 (fun ω => E ω i.succ) (aux_sym_352 (aux_sym_313 E (O.image Fin.castSucc)) Z)) :=
    (aux_lem_4968 hE h_step_26938 hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (aux_sym_352 (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (aux_sym_352 (aux_sym_313 E (O.image Fin.castSucc)) Z) := (h₁₂.aux_lem_58 (aux_lem_4968 hE h_step_26938 hsucc)).1
  have aux_sym_10764 : AuxNs2909 (aux_sym_352 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    aux_sym_3104.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = aux_sym_2232 η l • (L.G (n - (i + 1) + 1)).up n
      (aux_decl_292 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        aux_sym_2232 η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = aux_sym_2232 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have h_step_45809 : ∀ a, AuxNs3846 (J a) ∧ aux_sym_34 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [aux_sym_5952]; exact aux_lem_31904 L aux_sym_5649 (Nat.sub_le n a) (hunif _)
  have h_step_33147 : aux_sym_34 (aux_sym_352 (aux_sym_313 E (O.image Fin.castSucc)) Z) (aux_sym_4518 O J) := (aux_lem_5172 _).1.aux_sym_4518 fun b hb =>
    (h_step_45809 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => aux_decl_979 E i v ω i) = aux_decl_292 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [aux_decl_979, aux_decl_292]
  have h_step_53012 : ∀ v, aux_sym_34 (aux_sym_352 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((aux_iff_lem_1763 (E := fun a ω => aux_decl_979 E i v ω a)).1 (of_zmod_lem_2 hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine aux_sym_459 ((aux_lem_31904 L aux_sym_5649 (by omega) hS).2.mono fun ω ω' e => ?_)
      ((aux_lem_31904 L aux_sym_5649 (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [aux_decl_292, aux_sym_352, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, AuxNs3846 (x v) ∧ aux_sym_1233 L n (aux_decl_979 E i v) = x v ⊞₂ aux_sym_4518 O J := fun v => by
    obtain ⟨hS, h_step_38964⟩ := (aux_iff_lem_1763 (E := fun a ω => aux_decl_979 E i v ω a)).1 (of_zmod_lem_2 hE i v)
    obtain ⟨aux_sym_10930, h_step_19878⟩ : ∃ aux_sym_10930 : Fin n → W.M.F, aux_sym_10930 = fun a : Fin n => aux_sym_2232 η l • (L.G (n - a)).up n fun ω => aux_decl_979 E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, AuxNs3846 (aux_sym_10930 a) ∧ aux_sym_34 (fun ω => aux_decl_979 E i v ω a) (aux_sym_10930 a) := fun a => by
      rw [h_step_19878]; exact aux_lem_31904 L aux_sym_5649 (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, h_step_11735, hmem, hN⟩ := aux_mem_lem_1470 h_step_38964 hm
    have h_step_31482 : aux_sym_1233 L n (aux_decl_979 E i v) = aux_sym_4518 Finset.univ aux_sym_10930 := by rw [h_step_19878]; rfl
    have hon : aux_sym_10930 i = aux_sym_2232 η l • (L.G (n - (i + 1) + 1)).up n
        (aux_decl_292 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [h_step_19878]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have h_step_27837 : aux_sym_4518 O aux_sym_10930 = aux_sym_4518 O J := by
      simp only [aux_sym_4518]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [h_step_19878, aux_sym_5952]
      simp [aux_decl_979, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [h_step_31482, h_step_40281 h_step_38964 hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have h_step_12352 : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have h_step_31635 : aux_sym_10930 ⟨i + 1, h⟩ = aux_sym_2232 η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [h_step_19878]
        simp only [aux_decl_979, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = aux_sym_10930 i ⊞₂ aux_sym_10930 ⟨i + 1, h⟩ := by rw [hx, hon, h_step_31635]
      refine ⟨hxv ▸ hN _ (h_step_11735.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [h_step_40281 h_step_38964 hm hi', ← AuxNs938.aux_lem_58 h_step_11735 (hmem i) (hmem _)
        (AuxNs5943.aux_sym_4518 ⟨h_step_11735.zero, h_step_11735.smul, h_step_11735.box⟩ fun a _ => hmem a), h_step_12352, h_step_27837, hxv]
    · have h_step_12352 : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = aux_sym_10930 i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [aux_sym_6687.up, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4274]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [h_step_12352, h_step_27837, hxv]⟩
  have h_step_2030 : ∀ (v : ℤ) (w : W.M.F), aux_sym_34 Z w → aux_sym_1233 L n (aux_decl_979 E i v) ⊞₂ w = x v ⊞₂ (aux_sym_4518 O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (dist_eq_lem_62 hind (hsplit v).1 (h_step_53012 v) h_step_33147 (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hH : aux_sym_34 Z (aux_sym_5944 p c y 0) := of_zmod_lem_33 hc' hy 0
  have h_step_38787 : ∀ v, aux_sym_34 (aux_sym_352 (aux_sym_313 E (O.image Fin.castSucc)) Z) (aux_sym_4518 O J ⊞₂ y v) := fun v =>
    aux_sym_459 h_step_33147 ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have h_step_16059 := h_step_31095 L aux_sym_5649 (by omega) hk hc aux_sym_10764 hind h_step_38787 hx 0
  have aux_sym_6142 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => aux_sym_1233 L n (aux_decl_979 E i (c v)) ⊞₂ y v) = fun v => x (c v) ⊞₂ (aux_sym_4518 O J ⊞₂ y v) from
      funext fun v => h_step_2030 _ _ (hy v), h_step_16059.1, nnreal_of_zmod_finset_lem_2 h_step_40281 h_step_30679 L J aux_sym_5952 aux_sym_5649 hc hE h_step_26938 hy O,
    h_step_2030 0 _ (of_nnreal_lem_478 hH _), aux_sym_7451, aux_sym_7451, smul_smul, inv_mul_cancel₀ aux_sym_6142, one_smul]
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by rw [smul_smul, inv_mul_cancel₀ aux_sym_6142, one_smul], aux_sym_9889,
    NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_24286 : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (aux_sym_5944 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [h_step_16059.2, aux_sym_231, lo]
    have h_step_33618 : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left h_step_24286 (sq_nonneg _))
          (by linarith [aux_sym_5649.aux_sym_2271]) (by linarith [aux_sym_5649.aux_sym_5940]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have h_step_12493 : dist (aux_sym_5944 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := aux_sym_5944 p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (aux_sym_5944 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left h_step_12493 (by positivity)
    _ = 2 / t := by field_simp

end aux_sym_5167.E.AuxNs6906
