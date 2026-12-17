import Proofs.Matrix.MatrixSubmoduleLinearMap56
import Proofs.Matrix.MatrixSubringComplexMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1203
open aux_sym_6671 Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529.aux_sym_6270 Function
open W (auxDef_194 aux_sym_8415 aux_decl_190 aux_sym_816)
open aux_sym_10278 (aux_sym_3395 aux_sym_4509 AuxNs5727 aux_sym_8323)
open aux_sym_10665 (aux_sym_364 auxDef_10560)
open aux_sym_10665.P (aux_sym_4150 aux_sym_9938)
open AuxNs4961 (aux_sym_151 aux_sym_2745 aux_sym_9569 aux_sym_255 aux_sym_3081)
variable {F : ℕ → ℕ}

theorem aux_lem_14570 (g : AuxStruct114 F) (dec : AuxNs6432 F) {D : AuxStruct54} {R : ℕ} (sd : aux_sym_2788 D R) : ∃ (m : ℕ) (E : Fin m → AuxStruct54) (π : _) (ι : _), AuxNs399 D E π ι ∧
    ∀ j, aux_sym_2788 (E j) (A 2 (F R)) ∧ AuxNs4330 (F R) (π j) ∧ AuxNs4330 (F R) (ι j) ∧ (E j).n ≤ F R := by
  obtain ⟨m, E, π, ι, a, b⟩ := dec D R sd
  choose a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 using a
  have s := aux_sym_9924 sd (aux_sym_10656 g R)
  refine ⟨m, fun j => aux_sym_10665.P.aux_sym_8370 (aux_sym_41 (aux_sym_6135 j) aux_sym_4150), π, ι, ⟨fun j => ⟨fun e => (a2 j).1 ?_, (a2 j).2⟩, fun j => ⟨(aux_sym_6135 j).1, fun y u =>
    (aux_sym_10665.P.aux_eq_lem_1843 _).ge (aux_sym_41 (aux_sym_6135 j) u)⟩, aux_sym_1912, fun i j => a7 j i, fun y u => (Finset.sum_congr rfl fun j _ =>
      (aux_sym_6529.AuxNs5161.aux_eq_lem_8987 _ _ _).symm).trans (b y u), fun _ => rfl⟩, fun j => ⟨⟨AuxNs4961.aux_sym_7269 s.1, (aux_sym_9924 (a1 j) (aux_le_lem_2368 2 _)).2.1,
        aux_lem_2645 s.1 s.2.1.1 (a3 j) s.2.2⟩, a3 j, aux_sym_6438 j, (a1 j).2.1.1⟩⟩
  obtain ⟨v, -, k, -⟩ := ((aux_decl_187 (E j)).2.2.2.2 _ (aux_sym_41 (aux_sym_6135 j) aux_sym_4150)).2.2.1 _ aux_sym_4150
  rw [k, show aux_sym_4062 (π j) *ᵥ D.y₀ = 0 from e, mulVec_zero]

variable {D : AuxStruct54} {m : ℕ} {E : Fin m → AuxStruct54} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {B : ℕ} (cn : aux_sym_10665.auxDef_10560) (aux_sym_6806 : aux_sym_8323) (g : AuxStruct114 F) (c : AuxNs399 D E π ι) (sd : aux_sym_2788 D B)
  (h : ∀ j, aux_sym_2117 F (E j) (F (F B)) ∧ AuxNs4330 (F B) (π j) ∧ AuxNs4330 (F B) (ι j) ∧ (E j).n ≤ F B)
theorem aux_lem_17893 {R} {x : ∀ j, aux_sym_3583 (E j).n ℝ} (b : aux_sym_6058 R) (l : m ≤ R) (h : ∀ j, auxDef_6426 ℝ (A 2 R) (aux_sym_4062 (ι j) *ᵥ x j)) :
    auxDef_6426 ℝ (A 3 R) (aux_sym_3475 ι x) := fun i => by
  have := aux_lem_7928 (f := fun j => (aux_sym_4062 (ι j) *ᵥ x j) i.1) (AuxNs4961.aux_sym_7269 (j := 2) b) (aux_sym_151 ((Fintype.card_fin _).trans_le l)) fun j => h j i
  rwa [aux_eq_lem_9196, ← Finset.sum_apply] at this
section
include cn aux_sym_6806 g c sd h
theorem aux_sym_6831 {Γ} (l : AuxNs5727 D Γ B) (k j) : ∃ (Γ' : _) (T : Finset _) (s : _ → _ → ℂ), AuxNs5727 (E j) Γ' (F (F B)) ∧ ↑T ⊆ (E j).X ∧
    T.card ≤ F (F (F B)) * (k + 1) ^ aux_decl_190 (E j) ∧ (∀ t, s t ∈ AuxNs1597 (E j) Γ' k) ∧ ∀ f ∈ AuxNs1597 D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) →
      (fun t => f (aux_sym_3475 ι (update x j t))) ∈ AuxNs1597 (E j) Γ' k ∧ f (aux_sym_3475 ι x) = ∑ t ∈ T, f (aux_sym_3475 ι (update x j t)) * s t (x j) := by
  have b := (aux_sym_9924 sd (aux_sym_10656 g B)).1
  obtain ⟨Γ', l', t⟩ := c.aux_sym_120 (fun j => aux_lem_969 (h j).2.1) (fun j => aux_lem_969 (h j).2.2.1) cn aux_sym_6806 (Nat.factorial_pos _) l j
  have d := aux_sym_3081 b (j := 0) le_rfl
  replace l' := aux_lem_5725 l' (toF g (aux_sym_255 b (aux_sym_151 (aux_sym_10656 g B)) (aux_sym_9569 b (aux_sym_255 b (aux_sym_2745 b (by omega)) (aux_sym_255 b d d))
    (aux_sym_9569 b (aux_sym_151 (h j).2.2.2) (aux_sym_2745 b (by omega))))))
  obtain ⟨T, s, t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_3790 (AuxNs1597 (E j) Γ' k) (E j).X fun n f p q => (h j).1.dim _ le_rfl Γ' k n f l' (fun i => aux_sym_2220.2 (p i)) q
  exact ⟨Γ', T, s, l', t1, t2, aux_sym_9222, fun f p x q => ⟨t k f p x q, by simpa only [update_eq_self] using aux_sym_8421 _ (t k f p x q) _ (q j)⟩⟩
theorem le_of_complex_lem_107 {Γ k n} {f : _ → Fin n → ℂ} (l : AuxNs5727 D Γ B) (p : ∀ i, aux_sym_4509 D Γ 1 k (f · i)) (q : aux_sym_7591 D f) :
    n ≤ aux_sym_8270 F B * (k + 1) ^ aux_decl_190 D := by
  choose Γ' T s _ t1 t2 _ aux_sym_8421 using aux_sym_6831 cn aux_sym_6806 g c sd h l k
  have b := aux_sym_9924 sd ((aux_sym_10656 g B).trans ((aux_sym_10656 g _).trans (aux_sym_10656 g _)))
  have : LinearIndependent ℂ fun i (t : ∀ j, T j) => f (aux_sym_3475 ι fun j => t j) i := Fintype.linearIndependent_iff.2 fun a z =>
    Fintype.linearIndependent_iff.1 q a (funext fun y => by
      have w : (∑ i, a i • (f · i)) ∈ AuxNs1597 D Γ k := sum_mem fun i _ => Submodule.smul_mem _ _ (aux_sym_2220.1 (p i))
      have := aux_eq_zero_lem_1655 t1 (f := fun x => (∑ i, a i • (f · i)) (aux_sym_3475 ι x)) (fun j x u v => (aux_sym_8421 j _ w x u).2.trans
        (Finset.sum_eq_zero fun t r => mul_eq_zero_of_left (v t r) _)) (fun x u => by
          simpa using congrFun z fun j => ⟨x j, u j⟩) _ fun j => aux_sym_41 (c.h j) y.2
      simpa [show aux_sym_3475 ι (fun j => aux_sym_4062 (π j) *ᵥ y.1) = y from c.p _ y.2] using this)
  have := this.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_pi] at this
  refine (this.trans (Finset.prod_le_prod' fun j _ => (Fintype.card_coe _).trans_le (t2 j))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (aux_le_lem_10467 g (aux_sym_9569 b.1 (j := 0) le_rfl (c.aux_sym_2600.trans b.2.1.1))) (Nat.pow_le_pow_right k.succ_pos c.aux_lem_4350)
theorem aux_eq_zero_lem_92 {Γ k f} (a : k ≤ B) (l : AuxNs5727 D Γ B) (p : aux_sym_4509 D Γ 1 k f) (q : ∀ y, aux_sym_1951 D (aux_sym_8270 F B) y → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  choose Γ' _ _ t0 _ _ _ aux_sym_8421 using aux_sym_6831 cn aux_sym_6806 g c sd h l k
  have e := (aux_sym_10656 g (F B)).trans (aux_sym_10656 g _)
  have b := aux_sym_9924 sd ((aux_sym_10656 g B).trans e)
  intro y hy
  rw [← c.p y hy]
  refine aux_eq_zero_lem_1655 (X := fun j => (E j).X) (T := fun j => {t | aux_sym_1951 (E j) (F (F (F B))) t}) (fun j t u => u.1.1) (f := fun x => f (aux_sym_3475 ι x))
    (fun j x u v => ?_) (fun x u => q _ ⟨c.aux_lem_4294 fun j => (u j).1, aux_lem_30636 (aux_lem_17893 b.1 (c.aux_sym_2600.trans b.2.1.1) fun j =>
      aux_lem_2645 b.1 ((h j).2.2.2.trans e) (aux_sym_4876 (h j).2.2.1 e) (u j).2) (aux_le_lem_10467 g (j := 3) le_rfl)⟩) _ fun j => aux_sym_41 (c.h j) hy
  simpa only [update_eq_self] using (h j).1.aux_sym_4091 _ le_rfl _ k (a.trans ((aux_sym_10656 g B).trans (aux_sym_10656 g _))) _ (t0 j)
    (aux_sym_2220.2 (aux_sym_8421 j f (aux_sym_2220.1 p) x u).1) v _ (u j)
theorem aux_le_lem_473 (aux_sym_6886 : aux_sym_10665.aux_sym_4958) (fg : aux_sym_6529.auxDef_7921) (sr : ∀ j, AuxNs1643 F (E j) (F (F B))) {M} (lv : AuxNs34 M B) :
    ∃ Γ ≤ D.aux_sym_5807 M, ∃ k r u, AuxNs4464 (r := r) (aux_sym_8270 F) D B Γ k u := by
  have b := (aux_sym_9924 sd (aux_sym_10656 g B)).1
  have hd := fun j => aux_lem_969 (h j).2.1
  have hd' := fun j => aux_lem_969 (h j).2.2.1
  have d1 : (F B).factorial ≤ A 1 (F B) := aux_sym_3081 b (j := 0) le_rfl
  have d0 := (F B).factorial_pos
  generalize (F B).factorial = d at hd hd' d0 d1
  have aux_sym_3759 := mul_pos lv.1 (mul_pos d0 d0)
  have d2 : d * d ≤ A 2 (F B) := aux_sym_255 b d1 d1
  have aux_sym_10678 : M * (d * d) ≤ A 3 (F B) := aux_sym_255 b (aux_sym_151 (lv.2.2.trans (aux_sym_10656 g B))) d2
  choose Γ l k r u s using fun j => sr j _ le_rfl (M * (d * d) * (d * d)) ⟨mul_pos aux_sym_3759 (mul_pos d0 d0),
    (lv.2.1.mul_right _).mul_right _, toF g (j := 4) (aux_sym_255 b aux_sym_10678 (AuxNs4961.up d2))⟩
  choose a ha using fun j => Finset.dvd_prod_of_mem k (Finset.mem_univ j)
  have aux_sym_7858 := (aux_sym_10656 g B).trans ((aux_sym_10656 g _).trans (aux_sym_10656 g _))
  have aux_sym_5404 := aux_sym_9924 sd aux_sym_7858
  have aux_sym_9946 : (Finset.univ : Finset (Fin m)).card ≤ F (F (F B)) := (Finset.card_fin m).trans_le (c.aux_sym_2600.trans aux_sym_5404.2.1.1)
  have K0 : 0 < ∏ j, k j := Finset.prod_pos fun j _ => (s j).aux_sym_4243.2.1
  have aux_sym_3185 : F (F (F B)) ^ (Finset.univ : Finset (Fin m)).card ≤ A 1 (F (F (F B))) := aux_sym_9569 aux_sym_5404.1 (j := 0) le_rfl aux_sym_9946
  have K1 := (Finset.prod_le_pow_card _ k _ fun j _ => le_of_add_le_left (s j).sz.2.1).trans aux_sym_3185
  generalize ∏ j, k j = K at ha K0 K1
  have a0 : ∀ j, 0 < a j := fun j => Nat.pos_of_mul_pos_left (K0.trans_eq (ha j))
  have a1 := fun j => (Nat.le_mul_of_pos_left (a j) (s j).aux_sym_4243.2.1).trans ((ha j).ge.trans K1)
  have nz := fun y (hy : y ∈ D.X) j => ne_zero_of_complex_lem_58 aux_sym_6886 (s j).aux_sym_4243.2 (aux_sym_41 (c.h j) hy)
  have aux_sym_9982 := fun j => aux_sym_204 (S := aux_sym_6157 (π j)) (K := D.aux_sym_5807 (M * (d * d))) (fun γ t => (c.aux_sym_9054 hd hd' lv.2.1 t j).imp fun _ v =>
    ⟨aux_sym_10111 lv.2.1 v.1, v.2⟩) (s j).sz.1.2.1.ne'
  have e := (Fintype.equivFin (∀ j, Fin (a j) → Fin (r j))).symm
  have v1 : AuxNs5727 D (D.aux_sym_5807 (M * (d * d)) ⊓ ⨅ j, aux_decl_11 (aux_sym_6157 (π j)) (D.aux_sym_5807 (M * (d * d))) (Γ j)) (aux_sym_8270 F B) := by
    have t : (M * (d * d)) ^ D.n ^ 2 ≤ F (F B) :=
      toF g (j := 4) (aux_sym_9569 b aux_sym_10678 (aux_sym_9569 b (j := 2) (aux_sym_151 (sd.2.1.1.trans (aux_sym_10656 g B))) (aux_sym_2745 b (by omega))))
    refine aux_lem_5725 (aux_lem_27154 (Y := A 1 (F (F (F B)))) inf_le_left ?_ aux_sym_3759 (lv.2.1.mul_right _))
      (aux_le_lem_10467 g (j := 2) (aux_sym_255 aux_sym_5404.1 le_rfl (aux_sym_151 (t.trans (aux_sym_10656 g _)))))
    rw [Subgroup.inf_relIndex_left]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (aux_sym_9982 j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (aux_sym_9982 j).2.trans (s j).sz.1.2.2).trans aux_sym_3185)⟩
  have v2 : Fintype.card (∀ j, Fin (a j) → Fin (r j)) ≤ A 3 (F (F (F B))) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_le_pow_card _ _ (A 2 (F (F (F B)))) fun j _ =>
      aux_sym_9569 aux_sym_5404.1 (aux_sym_151 (le_of_add_le_right (s j).sz.2.1)) (a1 j)).trans (aux_sym_9569 aux_sym_5404.1 le_rfl (aux_sym_151 aux_sym_9946))
  refine ⟨_, inf_le_left.trans (aux_sym_10111 (dvd_mul_right _ _)), K, _, fun y => aux_sym_5630 a (fun j => u j (aux_sym_4062 (π j) *ᵥ y)) ∘ e,
    ⟨v1, aux_le_lem_10467 g (j := 4) (AuxNs4961.ad aux_sym_5404.1 (AuxNs4961.up K1) v2), fun B' t y p => ?_⟩,
    ⟨fun i => aux_sym_2220.2 (And.intro ?_ fun γ t y hy => ?_), K0, fun j f p => ?_⟩, fun y hy y' hy' ⟨z, z0, p⟩ => ?_⟩
  · have t1 := g.mono t
    have aux_sym_9222 := g.mono (g.mono t1)
    choose n z z0 w using fun j => (s j).sz.2.2 _ (g.mono t1) _ ⟨aux_sym_7610 (c.h j) p.1, aux_lem_30636 (aux_lem_2645 (b.trans t1)
      (sd.2.1.1.trans (t.trans (aux_sym_10656 g _))) (aux_sym_4876 (h j).2.1 t1) (aux_lem_30636 p.2 (aux_sym_10656 g _))) (toF g (j := 2) le_rfl)⟩
    have b' : aux_sym_6058 (F (F (F B'))) := aux_sym_5404.1.trans aux_sym_9222
    refine ⟨fun v => aux_ne_zero_lem_73 n (e.surjective.injective_comp_right v), _, Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) =>
      pow_ne_zero (a j) (z0 j), fun i => ?_⟩
    beta_reduce
    rw [Function.comp_apply, ← prod_eq_of_complex_lem_13 (w := fun j i => z j * u j (aux_sym_4062 (π j) *ᵥ y) i) fun _ _ => rfl]
    exact aux_lem_7231 (prod_of_card_lem_2 (AuxNs4961.aux_sym_7269 (j := 1) (AuxNs4961.aux_sym_7269 (j := 1) b')) (aux_sym_151 (aux_sym_151 (aux_sym_9946.trans aux_sym_9222))) fun j => prod_of_card_lem_2 (AuxNs4961.aux_sym_7269 (j := 1) b')
      ((Fintype.card_fin _).trans_le ((a1 j).trans (aux_lem_23026 1 aux_sym_9222))) fun _ => aux_lem_7231 (w j _) (aux_le_lem_2368 1 _)) (aux_le_lem_10467 g (j := 3) (by rw [aux_eq_lem_9196, aux_eq_lem_9196]))
  · exact aux_sym_10665.P.aux_sym_9876 ((aux_sym_10665.P.aux_sym_10006 D).prod_mem (t := Finset.univ) fun j _ => (aux_sym_10665.P.aux_sym_10006 D).prod_mem (t := Finset.univ) fun t _ =>
      aux_sym_5455 (c.h j) (c.b j) (aux_sym_2220.1 ((s j).aux_sym_4243.1 (e i j t))).1) fun y _ => by simp only [Function.comp_apply, aux_sym_5630, Finset.prod_apply]
  · choose _ δ t1 t2 using fun j => aux_sym_1259.1 (Subgroup.mem_iInf.1 t.2 j)
    rw [c.prod_eq_lem_130 t2 hy, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => (congrArg _ (ha j)).trans (pow_mul _ _ _)]
    exact prod_eq_of_complex_lem_13 (fun j i => (congrArg (u j · i) (aux_eq_lem_11243 (t2 j) y).symm).trans
      ((aux_sym_2220.1 ((s j).aux_sym_4243.1 i)).2 _ (t1 j) _ (aux_sym_41 (c.h j) hy))) _
  · choose Γ' T σ t0 t1 _ aux_sym_9222 aux_sym_8421 using aux_sym_6831 cn aux_sym_6806 g c sd h (Γ := D.aux_sym_5807 3) ⟨le_rfl, by
      rw [Subgroup.relIndex_self]; exact ⟨one_pos, le_trans (by norm_num) sd.1⟩⟩ (K * j)
    choose C hC using fun i t => aux_le_lem_1097 ((fg (E i) _ _ _ _ _ (c.s i) (s i).sz.1 (s i).aux_sym_4243.2.1 (s i).aux_sym_4243.1 (s i).aux_sym_4243.2.2).2 _ _ (a i * j) _
      (t0 i) (by rw [← mul_assoc, ← ha]; exact aux_sym_2220.2 (aux_sym_9222 i t)))
    refine ⟨(∑ x ∈ Fintype.piFinset T, ‖f (aux_sym_3475 ι x)‖) * ∏ i, ∑ t ∈ T i, |C i t|, fun y hy => ((congrArg (‖f ·‖) (c.p y hy)).ge.trans
      (aux_sym_7090 t1 (ω := fun i x => (∑ t ∈ T i, |C i t|) * (‖u i x‖ ^ a i) ^ j) (f := fun x => ‖f (aux_sym_3475 ι x)‖) (q := (0 ≤ ·))
        (fun i x z v z0 w => ?_) (fun _ _ _ _ => by positivity) (by positivity) (fun x v => Finset.single_le_sum
          (f := fun x => ‖f (aux_sym_3475 ι x)‖) (fun _ _ => norm_nonneg _) (Fintype.mem_piFinset.2 v)) _ fun i => aux_sym_41 (c.h i) hy)).trans ?_⟩
    · rw [(aux_sym_8421 i f p x v).2, Finset.sum_mul, Finset.mul_sum, ← pow_mul]
      exact norm_sum_le_of_le _ fun t r => norm_mul_le_of_le (w t r) ((hC i t _ (v i)).trans (by gcongr; exact le_abs_self _))
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← mul_assoc, e.surjective.pi_norm_comp]
    gcongr
    exact norm_prod_le_lem_2 (nz y hy)
  choose δ t1 t2 using fun j => (s j).sep _ (aux_sym_41 (c.h j) hy) _ (aux_sym_41 (c.h j) hy')
    (aux_lem_17904 a0 (nz y hy) z0 (e.surjective.injective_comp_right p) j)
  obtain ⟨γ, v, w⟩ := c.up hd hd' fun j => l j (t1 j)
  exact ⟨γ, ⟨v, Subgroup.mem_iInf.2 fun j => aux_sym_1259.2 ⟨v, _, t1 j, w j⟩⟩, ((c.p _ hy').symm.trans
    (congrArg (aux_sym_3475 ι) (funext t2))).trans (c.aux_eq_lem_6100 (la v) w hy).symm⟩
end
include cn aux_sym_6806 g in
theorem aux_sym_10405 (aux_sym_6886 : aux_sym_10665.aux_sym_4958) (fg : aux_sym_6529.auxDef_7921) : auxDef_13684 F := fun dec red hs D R sd => by
  obtain ⟨m, E, π, ι, c, h⟩ := aux_lem_14570 g dec sd
  have l : ∀ B ≥ R, A 2 (F R) ≤ F (F B) := fun B b => (toF g (j := 2) le_rfl).trans (g.mono (g.mono b))
  have k := fun B (b : B ≥ R) j => And.intro ((hs _ _ (h j).1 (c.s j)).1.mono le_rfl (l B b)) (And.intro (aux_sym_4876 (h j).2.1 (g.mono b))
    (And.intro (aux_sym_4876 (h j).2.2.1 (g.mono b)) ((h j).2.2.2.trans (g.mono b))))
  exact ⟨⟨sd, fun B b _ _ _ _ => le_of_complex_lem_107 cn aux_sym_6806 g c (aux_sym_9924 sd b) (k B b), fun B b _ _ a _ => aux_eq_zero_lem_92 cn aux_sym_6806 g c (aux_sym_9924 sd b) (k B b) a,
    fun B b M v => aux_lem_29947 ((red D B (aux_sym_9924 sd b)).2.2 M v.1 v.2.2) (aux_lem_14776 g (j := 1) (k := 99) (by omega) B)⟩,
    fun B b _ => aux_le_lem_473 cn aux_sym_6806 g c (aux_sym_9924 sd b) (k B b) aux_sym_6886 fg fun j => (hs _ _ (h j).1 (c.s j)).2.mono le_rfl (l B b)⟩

end aux_sym_4729.aux_sym_6445.AuxNs1203
