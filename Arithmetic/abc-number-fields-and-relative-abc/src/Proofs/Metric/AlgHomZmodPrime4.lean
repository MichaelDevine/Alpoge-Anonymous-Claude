import Proofs.Metric.ZmodPrimeDist21

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs6703

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ}

def aux_sym_313 {N : ℕ} (E : aux_sym_1797 → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : aux_sym_1797 → T → ZMod N :=
  fun ω b => E ω b

theorem aux_lem_4968 {N : ℕ} [NeZero N] {Δ : Type} {E : aux_sym_1797 → Fin (n + 1) → ZMod N} {Z : aux_sym_1797 → Δ}
    (hE : AuxNs2909 E)
    (h_step_26938 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (aux_sym_352 (aux_sym_313 E T) Z) :=
  aux_lem_14674 (AuxNs2909.aux_lem_20109 (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h =>
      hb (h ▸ t.2))
    (h_step_26938.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e)
        fun _ _ e => e)

theorem of_zmod_lem_2 {N : ℕ} [NeZero N] {E : aux_sym_1797 → Fin (n + 1) → ZMod N} (hE : AuxNs2909 E) (i : Fin n)
    (v : ℤ) :
    AuxNs2909 (aux_decl_979 E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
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

theorem aux_lem_31904 (L : AuxNs896 D η l) (aux_sym_5649 : aux_sym_1256.aux_sym_5591 p η l) {j : ℕ} (hj : j ≤ n)
    {E : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 E) : AuxNs3846 (aux_sym_2232 η l • (L.G j).up n E) ∧ aux_sym_34 E (aux_sym_2232 η l • (L.G j).up n E) :=
  have h := ((L.good j).zmod_lt_lem_8 aux_sym_5649 hj).1
  ⟨(h.aux_sym_3123 E hE).smul _, of_nnreal_lem_478 (h.eqv.aux_sym_35 hE) _⟩

theorem nnreal_of_zmod_finset_lem_2 (h_step_40281 : primeFinsetDef_18) (h_step_30679 : zmodPrimeNnrealDef_2) (L : AuxNs896 D η l) {k : ℕ}
    {c : Fin k → ℤ}
    {E : aux_sym_1797 → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : aux_sym_1797 → Δ} {y : Fin k → W.M.F}
    (J : Fin n → W.M.F)
    (aux_sym_5952 : ∀ a, J a = aux_sym_2232 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc)
    (aux_sym_5649 : aux_sym_1256.aux_sym_5591 p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : AuxNs2909 E) (h_step_26938 : Indep E Z)
    (hy : ∀ v, aux_sym_34 Z (y v))
    (T : Finset (Fin n)) : aux_sym_5944 p c (fun v => aux_sym_4518 T J ⊞₂ y v) 0 =
        (k : ℝ≥0) • aux_sym_4518 T J ⊞₂ aux_sym_5944 p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), AuxNs2909 fun ω => E ω b :=
      fun b => AuxNs2909.aux_sym_62 (E := fun α ω => E ω α) hE b
  have h_step_45809 : ∀ a, AuxNs3846 (J a) ∧ aux_sym_34 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [aux_sym_5952]; exact aux_lem_31904 L aux_sym_5649 (Nat.sub_le n a) (hunif _)
  have hind : AuxNs2970 fun a (ω : aux_sym_1797) => E ω (Fin.castSucc a) :=
    (aux_iff_lem_1763.1 (AuxNs2909.aux_sym_89 (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [aux_sym_4518]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (aux_sym_352 (aux_sym_313 E (T.image Fin.castSucc)) Z) :=
      aux_lem_4968 hE h_step_26938 (by simpa [Fin.castSucc_inj] using ha)
    have hT : aux_sym_34 (aux_sym_352 (aux_sym_313 E (T.image Fin.castSucc)) Z) (aux_sym_4518 T J) :=
        (aux_lem_5172 _).1.aux_sym_4518 fun b hb =>
      (h_step_45809 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
          ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, aux_sym_34 (aux_sym_352 (aux_sym_313 E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : aux_sym_34 (aux_sym_352 (aux_sym_313 E (T.image Fin.castSucc)) Z) (aux_sym_5944 p c y 0) := of_zmod_lem_33 hc' hy' 0
    rw [h_step_40281 hind (fun b => h_step_45809 b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (dist_eq_lem_62 hi (h_step_45809 a).1 (h_step_45809 a).2 hT (hy' v)).2.symm]
    rw [aux_sym_5952 a, h_step_30679 L aux_sym_5649 (Nat.sub_le n a) hc (hunif _) hi (fun v => aux_sym_459 hT (hy' v)) _ 0,
        ih, aux_sym_7451,
      mul_smul, ← aux_sym_5952 a]
    exact (dist_eq_lem_62 hi ((h_step_45809 a).1.smul k) (of_nnreal_lem_478 (h_step_45809 a).2 k) (of_nnreal_lem_478 hT k) hH).2

end AuxNs6703

open AuxNs6703 in
theorem aux_lem_2124 (h_step_40281 : primeFinsetDef_18) (h_step_30679 : zmodPrimeNnrealDef_2) (h_step_31095 : zmodPrimeDistDef) :
    AuxNs6703 := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i aux_sym_5649 ht hη hk hlk hc hE h_step_26938 hy
  have hunif : ∀ b : Fin (n + 1), AuxNs2909 fun ω => E ω b :=
      fun b => AuxNs2909.aux_sym_62 (E := fun α ω => E ω α) hE b
  have aux_sym_7472 := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e =>
        ha.1 (Fin.castSucc_injective n e)⟩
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
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = aux_sym_2232 η l • (L.G (n - a)).up n fun ω =>
      E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have h_step_45809 : ∀ a, AuxNs3846 (J a) ∧ aux_sym_34 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [aux_sym_5952]; exact aux_lem_31904 L aux_sym_5649 (Nat.sub_le n a) (hunif _)
  have h_step_33147 : aux_sym_34 (aux_sym_352 (aux_sym_313 E (O.image Fin.castSucc)) Z) (aux_sym_4518 O J) :=
      (aux_lem_5172 _).1.aux_sym_4518 fun b hb =>
    (h_step_45809 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
        ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => aux_decl_979 E i v ω i) =
      aux_decl_292 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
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
    obtain ⟨aux_sym_10930, h_step_19878⟩ : ∃ aux_sym_10930 : Fin n → W.M.F, aux_sym_10930 = fun a : Fin n =>
        aux_sym_2232 η l • (L.G (n - a)).up n fun ω => aux_decl_979 E i v ω a :=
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
  have h_step_2030 : ∀ (v : ℤ) (w : W.M.F), aux_sym_34 Z w → aux_sym_1233 L n (aux_decl_979 E i v) ⊞₂ w =
      x v ⊞₂ (aux_sym_4518 O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (dist_eq_lem_62 hind (hsplit v).1 (h_step_53012 v) h_step_33147
          (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  have hH : aux_sym_34 Z (aux_sym_5944 p c y 0) := of_zmod_lem_33 hc' hy 0
  have h_step_38787 : ∀ v, aux_sym_34 (aux_sym_352 (aux_sym_313 E (O.image Fin.castSucc)) Z) (aux_sym_4518 O J ⊞₂ y v) := fun v =>
    aux_sym_459 h_step_33147 ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have h_step_16059 := h_step_31095 L aux_sym_5649 (by omega) hk hc aux_sym_10764 hind h_step_38787 hx 0
  have aux_sym_6142 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => aux_sym_1233 L n (aux_decl_979 E i (c v)) ⊞₂ y v) = fun v =>
      x (c v) ⊞₂ (aux_sym_4518 O J ⊞₂ y v) from
      funext fun v => h_step_2030 _ _ (hy v), h_step_16059.1,
          nnreal_of_zmod_finset_lem_2 h_step_40281 h_step_30679 L J aux_sym_5952 aux_sym_5649 hc hE h_step_26938 hy O,
    h_step_2030 0 _ (of_nnreal_lem_478 hH _), aux_sym_7451, aux_sym_7451, smul_smul, inv_mul_cancel₀ aux_sym_6142, one_smul]
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by
      rw [smul_smul, inv_mul_cancel₀ aux_sym_6142, one_smul], aux_sym_9889,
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs4986

theorem dist_le_lem_145 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (s : Finset σ)
    (x y : σ → X) :
    dist (aux_sym_4518 s x) (aux_sym_4518 s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [aux_sym_4518, aux_sym_4518, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem aux_lem_26341 {k N : ℕ} [NeZero N] {E : aux_sym_1797 → Fin k → ZMod N} (hE : AuxNs2909 E) (a : Fin k) :
    AuxNs2909 fun ω => E ω a :=
  hE.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem of_zmod_lem_2 {n N : ℕ} [NeZero N] {E : aux_sym_1797 → Fin (n + 1) → ZMod N} (hE : AuxNs2909 E) (i : Fin n)
    (v : ℤ) :
    AuxNs2909 (aux_decl_979 E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (aux_lem_30302 φ surj)

theorem aux_lt_lem_1132 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (aux_sym_5952 : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (aux_sym_5010 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ aux_sym_5952 (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast aux_sym_5010 (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem aux_ne_lem_145 {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : AuxNs423 n q) {J : ℝ} (aux_sym_5952 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (aux_sym_5010 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := aux_sym_5010 a
  have := aux_sym_5010 b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := aux_lt_lem_1132 aux_sym_5952 hq aux_sym_5010 h' hb
    omega
  · have := aux_lt_lem_1132 aux_sym_5952 hq aux_sym_5010 h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]

theorem of_zmod_nnreal_lem_12 {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : AuxNs413 W} (L : AuxNs896 D η l)
    (h : aux_sym_1256.aux_sym_5591 p η l)
    {F : aux_sym_1797 → Fin n → ZMod (p ^ n)} (hF : AuxNs2909 F) (g : auxDef_4947) : g • aux_sym_1233 L n F =
        aux_sym_1233 L n (aux_decl_574 g F) := by
  rw [aux_sym_1233, aux_sym_1233, eq_of_finset_lem_52]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).zmod_lt_lem_8 h (Nat.sub_le n a)).1.eqv g _ (aux_lem_26341 hF a)]
  rfl

theorem dist_le_of_zmod_nnreal_lem_2 {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : AuxNs413 W} (L : AuxNs896 D η l)
    (h : aux_sym_1256.aux_sym_5591 p η l) (hN : AuxNs4519 p n l θ R t J) {j : ℕ} (hj : j ≤ n)
    {A C : aux_sym_1797 → ZMod (p ^ n)}
    (hA : AuxNs2909 A) (hC : AuxNs2909 C) (hτ : aux_sym_297 (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (aux_sym_2232 η l • (L.G j).up n A) (aux_sym_2232 η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).zmod_lt_lem_8 h hj
  have aux_sym_5952 : 16 ≤ J := by nlinarith [hN.aux_sym_6188.2.1, hN.aux_sym_6188.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) aux_sym_5952
  have aux_sym_8999 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h_step_31128 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ aux_sym_8999 hi 3
    norm_num at this ⊢
    linarith
  have m := dist_log_le_of_nnreal_lem_6 (of_nnreal_lem_157 r.1.eqv (aux_sym_2232 η l)) (aux_sym_85.1 (r.2.2.1.smul (aux_sym_2232 η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.aux_sym_6188.1.trans hN.aux_sym_6188.2.2
  have hlo : (aux_sym_2232 η l : ℝ) ≤ l := by
    rw [aux_sym_2232, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.aux_sym_5940, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.aux_sym_2300
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have aux_sym_7933 : (0 : ℝ) ≤ aux_sym_2232 η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end AuxNs4986

theorem aux_lem_12956 : AuxNs4986 := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq aux_sym_5010 hI hu hA aux_sym_6589 hE h_step_36807
  have aux_sym_5952 : 16 ≤ J := by nlinarith [hN.aux_sym_6188.2.1, hN.aux_sym_6188.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have h_step_43164 := (c.aux_sym_1207 i).1
  have h_step_5984 := (c.aux_sym_1207 i).2
  set g := (c.box i).g v with hg
  have h_step_55918 : Renaming g.1 I := by
    refine ((c.box i).aux_sym_9758 v).mono ?_
    rw [h_step_43164, h_step_5984]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → aux_decl_574 g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).aux_sym_2423 v
      rw [h_step_5984] at this
      rcases a with ⟨a, aux_sym_2090⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.eq_of_finset_lem_117 ((c.box i).aux_sym_9758 v) ?_ (finset_lem_55 _ _)
      rw [h_step_43164, h_step_5984, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨AuxNs4986.aux_ne_lem_145 c hJ1 hq aux_sym_5010 (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        AuxNs4986.aux_ne_lem_145 c hJ1 hq aux_sym_5010 ha' a.2.le hi1⟩
  have h_step_40088 : aux_decl_574 g (c.X i) = aux_sym_76 (c.X i) fun ω => (v : ℤ) * aux_sym_1850 (c.X (i + 1)) ω := by
    have := (c.box i).aux_sym_3776 v
    rw [h_step_43164, h_step_5984] at this
    exact this
  have h_step_55349 : ∀ a : ℕ, a ≤ n → auxDef_10189 (c.X a) (aux_sym_9859 I) := fun a ha =>
    AuxNs811.aux_lem_31701 ((finset_lem_55 _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      auxDef_10189 (fun ω a => aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X (f a))) ω) (aux_sym_9859 I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((aux_sym_1850 (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((aux_sym_1850 (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [aux_sym_1850, aux_sym_1850, h_step_55349 _ (hf a) ω ω' e]
  have hB : AuxNs2909 (aux_decl_979 E i v) := AuxNs4986.of_zmod_lem_2 hE i v
  have hBI : Indep (aux_decl_979 E i v) (aux_sym_9859 I) :=
    AuxNs1721.aux_lem_28188 h_step_36807 fun ω ω' e => by unfold aux_decl_979; rw [e]
  have h_step_45446 : auxDef_10189 (aux_sym_9859 I) (aux_decl_574 g⁻¹ (aux_sym_9859 I)) := by
    have d : auxDef_10189 (aux_decl_574 g (aux_sym_9859 I)) (aux_sym_9859 I) :=
      AuxNs811.aux_lem_31701 (aux_sym_1069.of_finset_lem_187 h_step_55918 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [aux_eq_lem_908] using AuxNs6234.aux_lem_9686 d g⁻¹
  have hF : AuxNs2909 (aux_decl_574 g⁻¹ (aux_decl_979 E i v)) := hB.aux_decl_574 g⁻¹
  have hFI : Indep (aux_decl_574 g⁻¹ (aux_decl_979 E i v)) (aux_sym_9859 I) := AuxNs1721.aux_lem_22720 (hBI.aux_decl_574 g⁻¹) h_step_45446
  set F' : aux_sym_1797 → Fin n → ZMod (p ^ n) := fun ω a =>
      aux_decl_574 g⁻¹ (aux_decl_979 E i v) ω a + aux_sym_4713 _ (aux_sym_1850 (c.X a)) ω with h_step_28113
  have hF' : AuxNs2909 F' := (AuxNs1721.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, aux_sym_5795, aux_sym_5795, AuxNs4986.of_zmod_nnreal_lem_12 L hP hF' g,
      AuxNs4986.of_zmod_nnreal_lem_12 L hP hF g,
    aux_eq_lem_14362] at key
  have hC : ∀ ω a, aux_decl_574 g F' ω a = aux_decl_979 E i v ω a + aux_sym_4713 _ (aux_sym_1850 (aux_decl_574 g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (aux_eq_lem_14362 g (aux_decl_979 E i v)) ω) a]
    rfl
  have hAU : AuxNs2909 (aux_decl_979 (fun ω a => E ω a + aux_sym_4713 _ (aux_sym_1850 (c.X a)) ω) i v) :=
    AuxNs4986.of_zmod_lem_2 (AuxNs1721.shift hE h_step_36807
        (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => aux_decl_979 (fun ω a => E ω a + aux_sym_4713 _ (aux_sym_1850 (c.X a)) ω) i v ω a) =
      fun ω => aux_decl_574 g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [aux_decl_979, ha]
  have aux_sym_8036 : c.name i ≠ c.name (i + 1) := AuxNs4986.aux_ne_lem_145 c hJ1 hq aux_sym_5010 (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * aux_sym_1850 (c.X (i + 1)) ω :=
    AuxNs1721.aux_lem_22720 (AuxNs325.aux_lem_18645 aux_sym_8036) fun ω ω' e => by simp only [aux_sym_1850, e]
  have h_step_3873 := aux_le_lem_4354 (AuxNs325.aux_lem_11655 (aux_sym_5010 i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [aux_sym_1850]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have aux_sym_398 : ∀ ω, aux_decl_979 (fun ω a => E ω a + aux_sym_4713 _ (aux_sym_1850 (c.X a)) ω) i v ω i ≠ aux_decl_574 g F' ω i →
      aux_sym_1850 (aux_sym_76 (c.X i) fun ω => (v : ℤ) * aux_sym_1850 (c.X (i + 1)) ω) ω ≠ aux_sym_1850 (c.X i) ω + (v : ℤ) * aux_sym_1850
               (c.X (i + 1)) ω := by
    intro ω aux_sym_8036 heq
    apply aux_sym_8036
    rw [hC, h_step_40088]
    have e1 : aux_sym_1850 (c.X (i.castSucc : ℕ)) ω = aux_sym_1850 (c.X i) ω := rfl
    have e2 : aux_sym_1850 (c.X (i.succ : ℕ)) ω = aux_sym_1850 (c.X (i + 1)) ω := rfl
    simp only [aux_decl_979, aux_sym_4713, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have h_step_42409 : (0 : ℝ) < q i := by
      have := aux_sym_5010 i
      exact_mod_cast (by omega : 0 < q i)
    have aux_sym_1386 := hq i i.2
    have h_step_35628 : 0 < J := by linarith
    have aux_sym_8999 : 0 ≤ J⁻¹ := inv_nonneg.2 h_step_35628.le
    have h_step_42304 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one aux_sym_8999 h_step_42304 (by norm_num : 3 ≤ 5)
      have := pow_nonneg aux_sym_8999 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ h_step_42409]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (AuxNs1721.aux_le_lem_3747 aux_sym_398).trans (h_step_3873.trans bound)
  refine (dist_triangle _ (aux_sym_1233 L n (aux_decl_574 g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((dist_le_lem_191 _ _ _).trans ((AuxNs4986.dist_le_lem_145 _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact AuxNs4986.dist_le_of_zmod_nnreal_lem_2 L hP hN (Nat.sub_le _ _) (AuxNs4986.aux_lem_26341 hAU i)
    (AuxNs4986.aux_lem_26341 (hF'.aux_decl_574 g) i) hτ

end aux_sym_5167.E.AuxNs6906

end

end
