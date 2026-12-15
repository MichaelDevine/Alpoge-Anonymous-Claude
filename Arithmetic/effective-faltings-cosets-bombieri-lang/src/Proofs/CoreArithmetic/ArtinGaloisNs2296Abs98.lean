module

public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

namespace Corollaries.ArtinGaloisNs2296

open Finset

variable {α : Type}

private def absDef_98 (m : ℕ → α → α) (n : ℕ) (x : α) : ℕ → α
  | 0 => x
  | k + 1 => m (n - 1 - k) (absDef_98 m n x k)

private def absDef_230 (g : α → ℕ) (m : ℕ → α → α) (step : ℕ → α → ℕ → ℕ) (n : ℕ) (x : α) :
    ℕ → ℕ
  | 0 => g (absDef_98 m n x n)
  | j + 1 => step j (absDef_98 m n x (n - 1 - j)) (absDef_230 g m step n x j)

private theorem core_arithmetic_eq_lem_14674 (m : ℕ → α → α) {n j : ℕ} (x : α) (hj : j + 1 ≤ n) :
    absDef_98 m n x (n - j) = m j (absDef_98 m n x (n - 1 - j)) := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - 1 - j, by omega⟩
  rw [hk, absDef_98, show n - 1 - k = j by omega, show n - 1 - j = k by omega]

private theorem abs_le_lem_1462 {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) (n : ℕ) (x : α) :
    ∀ j, j ≤ n → absDef_230 g m step n x j = f j (absDef_98 m n x (n - j))
  | 0, _ => by rw [absDef_230, h0, Nat.sub_zero]
  | j + 1, hj => by
    rw [absDef_230, abs_le_lem_1462 h0 hs n x j (by omega), core_arithmetic_eq_lem_14674 m x hj, hs,
      show n - (j + 1) = n - 1 - j by omega]

variable [Primcodable α]

private theorem computable_eq_lem_380 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_eq_lem_818 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1184 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_eq_lem_380.to_comp.comp hf hg

private theorem computable_eq_lem_252 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_eq_lem_1020 {f : α → ℕ} (hf : Computable f) : Computable fun a => f a + 1 :=
  computable_eq_lem_818 hf (Computable.const 1)

private theorem computable_sum_mem_lem_16 {t : α → ℕ → ℕ} (ht : Computable fun p : α × ℕ => t p.1 p.2)
    {r : α → ℕ} (hr : Computable r) : Computable fun a => ∑ i ∈ range (r a), t a i := by
  refine (Computable.nat_rec (f := r) (g := fun _ => 0) (h := fun a q => q.2 + t a q.1) hr
    (Computable.const 0) (computable_eq_lem_818 (Computable.snd.comp Computable.snd)
      (ht.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro a
  dsimp only
  induction r a with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]

private theorem core_arithmetic_eq_of_computable_lem_30 {m : ℕ → α → α}
    (hm : Computable fun p : ℕ × α => m p.1 p.2) :
    Computable fun q : (ℕ × α) × ℕ => absDef_98 m q.1.1 q.1.2 q.2 := by
  have witt_subspace_eq_lem_336 : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have core_arithmetic_exists_lem_182 : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.2 := Computable.snd
  have hd := computable_eq_lem_252 (computable_eq_lem_252 (Computable.fst.comp (Computable.fst.comp r1))
    (Computable.const 1)) (Computable.fst.comp r2)
  have hnext := hm.comp (hd.pair (Computable.snd.comp r2))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2) (g := fun q => q.1.2)
    (h := fun q p => m (q.1.1 - 1 - p.1) p.2) core_arithmetic_exists_lem_182 (Computable.snd.comp witt_subspace_eq_lem_336) hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (m (n - 1 - k)) ih

private theorem core_arithmetic_eq_of_computable_lem_36 {g : α → ℕ} {m : ℕ → α → α} {step : ℕ → α → ℕ → ℕ}
    (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (core_arithmetic_exists_lem_630 : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) :
    Computable fun q : (ℕ × α) × ℕ => absDef_230 g m step q.1.1 q.1.2 q.2 := by
  have hA := core_arithmetic_eq_of_computable_lem_30 hm
  have witt_subspace_eq_lem_336 : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have core_arithmetic_exists_lem_182 : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.2 := Computable.snd
  have h_dvd_hyp_216 := Computable.fst.comp r1
  have h_dvd_hyp_182 := Computable.fst.comp r2
  have hbase := hg.comp (hA.comp (witt_subspace_eq_lem_336.pair (Computable.fst.comp witt_subspace_eq_lem_336)))
  have hd := computable_eq_lem_252 (computable_eq_lem_252 (Computable.fst.comp h_dvd_hyp_216) (Computable.const 1)) h_dvd_hyp_182
  have hnext := core_arithmetic_exists_lem_630.comp (h_dvd_hyp_182.pair ((hA.comp (h_dvd_hyp_216.pair hd)).pair (Computable.snd.comp r2)))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2)
    (g := fun q => g (absDef_98 m q.1.1 q.1.2 q.1.1))
    (h := fun q p => step p.1 (absDef_98 m q.1.1 q.1.2 (q.1.1 - 1 - p.1)) p.2) core_arithmetic_exists_lem_182
    hbase hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step k (absDef_98 m n x (n - 1 - k))) ih

private theorem core_arithmetic_eq_of_computable_lem_10 {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (core_arithmetic_exists_lem_630 : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) :
    Computable fun p : ℕ × α => f p.1 p.2 := by
  have coreArithmeticDef_2274 : Computable fun p : ℕ × α => p := Computable.id
  have hfst : Computable fun p : ℕ × α => p.1 := Computable.fst
  refine ((core_arithmetic_eq_of_computable_lem_36 hg hm core_arithmetic_exists_lem_630).comp (coreArithmeticDef_2274.pair hfst)).of_eq fun p => ?_
  change absDef_230 g m step p.1 p.2 p.1 = f p.1 p.2
  rw [abs_le_lem_1462 h0 hs p.1 p.2 p.1 le_rfl, Nat.sub_self, absDef_98]

private theorem computable_eq_lem_424 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => linearRecurrenceDef_226 (n x) (e x) (H x) :=
  computable_eq_lem_1218 (computable_eq_lem_1184 (Computable.const 2) (computable_eq_lem_1184 (computable_eq_lem_1020 he) hn))
    (computable_eq_lem_1218 (computable_eq_lem_1184 (computable_eq_lem_1020 he) hn) hH)

private theorem computable_eq_lem_686 {e : α → ℕ} (he : Computable e) :
    Computable fun x => linearRecurrenceDef_28 (e x) :=
  computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 2) he) he) he

private theorem computable_eq_lem_496 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => linearRecurrenceDef_182 (n x) (e x) (H x) :=
  computable_eq_lem_1184
    (computable_eq_lem_1218
     (computable_eq_lem_1218
      (computable_eq_lem_1218 (computable_eq_lem_1020 (computable_eq_lem_1218 (Computable.const 2) he))
       (computable_eq_lem_1184
        (computable_eq_lem_1020 (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 2) he) he)) hn))
      (computable_eq_lem_1020 he)) hH) (computable_eq_lem_1020 (computable_eq_lem_1218 (Computable.const 2) he))

private theorem computable_eq_lem_622 {e : α → ℕ} (he : Computable e) :
    Computable fun x => linearRecurrenceDef_164 (e x) :=
  computable_eq_lem_818 (computable_eq_lem_686 he) he

private theorem computable_eq_lem_256 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => absDef_102 (n x) (e x) (H x) :=
  computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1184 (computable_eq_lem_1020 he) hn) hH)
    (computable_eq_lem_496 hn he hH)

private theorem computable_eq_lem_440 {s e : α → ℕ} (hs : Computable s) (he : Computable e) :
    Computable fun x => absDef_578 (s x) (e x) :=
  computable_eq_lem_1218 hs (computable_eq_lem_686 he)

private theorem computable_eq_lem_112 {s n e H : α → ℕ} (hs : Computable s) (hn : Computable n)
    (he : Computable e) (hH : Computable H) :
    Computable fun x => absDef_360 (s x) (n x) (e x) (H x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      absDef_360 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have matrixLinearDef_936 : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := matrixLinearDef_936.comp mt
    have log_sum_prod_exists_lem := g1.comp mt
    have abelian_heights_eq_lem_2914 := g2.comp mt
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have s1 := matrixLinearDef_936.comp st
    have s2 := g1.comp st
    have witt_subspace_eq_lem_2272 := g2.comp st
    have witt_subspace_eq_lem_3180 : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    refine core_arithmetic_eq_of_computable_lem_10
      (f := fun s (x : ℕ × ℕ × ℕ) => absDef_360 s x.1 x.2.1 x.2.2)
      (g := fun x => x.2.2)
      (m := fun _ x => (x.1, x.2.1, linearRecurrenceDef_226 (x.1 + 1) x.2.1 x.2.2))
      (step := fun _ x v => (linearRecurrenceDef_28 x.2.1 + 1) ^ x.1 *
        linearRecurrenceDef_182 x.1 x.2.1 (linearRecurrenceDef_226 (x.1 + 1) x.2.1 x.2.2) * v + x.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair m1
              (Computable.pair log_sum_prod_exists_lem (computable_eq_lem_424 (computable_eq_lem_1020 m1) log_sum_prod_exists_lem abelian_heights_eq_lem_2914))
    · exact computable_eq_lem_818
              (computable_eq_lem_1218
               (computable_eq_lem_1218 (computable_eq_lem_1184 (computable_eq_lem_1020 (computable_eq_lem_686 s2)) s1)
                (computable_eq_lem_496 s1 s2
                 (computable_eq_lem_424 (computable_eq_lem_1020 s1) s2 witt_subspace_eq_lem_2272))) witt_subspace_eq_lem_3180) witt_subspace_eq_lem_2272
  exact base.comp (hs.pair (hn.pair (he.pair hH)))

private theorem computable_eq_lem_196 {n e : α → ℕ} (hn : Computable n) (he : Computable e) :
    Computable fun x => linearRecurrenceDef_72 (n x) (e x) :=
  computable_eq_lem_1218 (computable_eq_lem_1184 (Computable.const 2) hn) (computable_eq_lem_1020 he)

private theorem computable_eq_lem_274 {n E IsCombinatoricsGraphPropPred20 e a : α → ℕ} (hn : Computable n)
    (hE : Computable E) (h_mem_hyp_4030 : Computable IsCombinatoricsGraphPropPred20) (he : Computable e) (ha : Computable a) :
    Computable fun x => linearRecurrenceDef_138 (n x) (E x) (IsCombinatoricsGraphPropPred20 x) (e x) (a x) :=
  computable_eq_lem_818
    (computable_eq_lem_818
     (computable_eq_lem_818 h_mem_hyp_4030
      (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 2) he) (computable_eq_lem_196 hn hE)))
     (computable_eq_lem_196 hn hE))
    (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 2) he)
     (computable_eq_lem_1020 (computable_eq_lem_1218 (computable_eq_lem_1020 ha) (computable_eq_lem_1020 hE))))

private theorem computable_eq_lem_410 {n E IsCombinatoricsGraphPropPred20 a z : α → ℕ} (hn : Computable n)
    (hE : Computable E) (h_mem_hyp_4030 : Computable IsCombinatoricsGraphPropPred20) (ha : Computable a) (hz : Computable z) :
    Computable fun x => absDef_266 (n x) (E x) (IsCombinatoricsGraphPropPred20 x) (a x) (z x) :=
  computable_eq_lem_1020
    (computable_eq_lem_818 (computable_eq_lem_1184 hz (computable_eq_lem_1020 ha))
     (computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1184 (computable_eq_lem_1020 hE) hn) h_mem_hyp_4030)
      (computable_eq_lem_1184 (Computable.const 2) hE)))

private theorem computable_eq_lem_906 {n s e H a : α → ℕ} (hn : Computable n) (hs : Computable s)
    (he : Computable e) (hH : Computable H) (ha : Computable a) :
    Computable fun x => absDef_416 (n x) (s x) (e x) (H x) (a x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      absDef_416 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have matrixLinearDef_936 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have coreArithmeticDef_2204 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := matrixLinearDef_936.comp mt
    have log_sum_prod_exists_lem := g1.comp mt
    have abelian_heights_eq_lem_2914 := g2.comp mt
    have val_fld_1812 := coreArithmeticDef_2204.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := matrixLinearDef_936.comp st
    have s2 := g1.comp st
    have witt_subspace_eq_lem_2272 := g2.comp st
    have witt_subspace_eq_lem_3180 := coreArithmeticDef_2204.comp st
    have witt_subspace_le_lem_560 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine core_arithmetic_eq_of_computable_lem_10
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => absDef_416 n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.2.1)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2))
      (step := fun n x v => v +
        x.1 * linearRecurrenceDef_138 n (absDef_578 x.1 x.2.1) (absDef_360 x.1 n x.2.1 x.2.2.1) x.2.1
          x.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair (computable_eq_lem_1218 m1 (computable_eq_lem_1020 log_sum_prod_exists_lem))
              (Computable.pair log_sum_prod_exists_lem (Computable.pair abelian_heights_eq_lem_2914 val_fld_1812))
    · exact computable_eq_lem_818 witt_subspace_le_lem_560
              (computable_eq_lem_1218 s1
               (computable_eq_lem_274 s0 (computable_eq_lem_440 s1 s2)
                (computable_eq_lem_112 s1 s0 s2 witt_subspace_eq_lem_2272) s2 witt_subspace_eq_lem_3180))
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair ha))))

private theorem computable_eq_lem_254 {n s e H a z : α → ℕ} (hn : Computable n)
    (hs : Computable s) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hz : Computable z) :
    Computable fun x => absDef_556 (n x) (s x) (e x) (H x) (a x) (z x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      absDef_556 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    have matrixLinearDef_936 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have coreArithmeticDef_2204 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have artin_galois_eq_lem_10278 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := matrixLinearDef_936.comp mt
    have log_sum_prod_exists_lem := g1.comp mt
    have abelian_heights_eq_lem_2914 := g2.comp mt
    have val_fld_1812 := coreArithmeticDef_2204.comp mt
    have val_fld_5106 := artin_galois_eq_lem_10278.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := matrixLinearDef_936.comp st
    have s2 := g1.comp st
    have witt_subspace_eq_lem_2272 := g2.comp st
    have witt_subspace_eq_lem_3180 := coreArithmeticDef_2204.comp st
    have witt_subspace_le_lem_560 := artin_galois_eq_lem_10278.comp st
    have core_arithmetic_eq_lem_5898 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine core_arithmetic_eq_of_computable_lem_10
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        absDef_556 n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (g := fun _ => 0)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      (step := fun n x v => v +
        absDef_266 n (absDef_578 x.1 x.2.1) (absDef_360 x.1 n x.2.1 x.2.2.1)
          x.2.2.2.1 x.2.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair (computable_eq_lem_1218 m1 (computable_eq_lem_1020 log_sum_prod_exists_lem))
              (Computable.pair log_sum_prod_exists_lem (Computable.pair abelian_heights_eq_lem_2914 (Computable.pair val_fld_1812 val_fld_5106)))
    · exact computable_eq_lem_818 core_arithmetic_eq_lem_5898
              (computable_eq_lem_410 s0 (computable_eq_lem_440 s1 s2)
               (computable_eq_lem_112 s1 s0 s2 witt_subspace_eq_lem_2272) witt_subspace_eq_lem_3180 witt_subspace_le_lem_560)
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair (ha.pair hz)))))

private theorem computable_eq_lem_698 {r A a : α → ℕ} (hr : Computable r) (hA : Computable A)
    (ha : Computable a) : Computable fun x => linearRecurrenceDef_208 (r x) (A x) (a x) :=
  computable_eq_lem_1218 hr
    (computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 2) hr) (computable_eq_lem_1020 ha))
     (computable_eq_lem_1020
      (computable_eq_lem_818
       (computable_eq_lem_1218 (Computable.const 3)
        (computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1020 hr) hA)
         (computable_eq_lem_818 (computable_eq_lem_1020 (Computable.const 1)) (Computable.const 2))))
       (computable_eq_lem_1218
        (computable_eq_lem_1218 (Computable.const 2) (computable_eq_lem_1184 hr (Computable.const 2)))
        (computable_eq_lem_818 (Computable.const 2) hA)))))

private theorem computable_eq_lem_810 {r b : α → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable fun x => linearRecurrenceDef_214 (r x) (b x) :=
  computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 18) (computable_eq_lem_1020 hr)) (computable_eq_lem_1020 hb)

private theorem computable_eq_lem_1080 {r A a b : α → ℕ} (hr : Computable r)
    (hA : Computable A) (ha : Computable a) (hb : Computable b) :
    Computable fun x => linearRecurrenceDef_68 (r x) (A x) (a x) (b x) :=
  computable_eq_lem_1020
    (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 6) (computable_eq_lem_698 hr hA ha))
     (computable_eq_lem_1020 hb))

private theorem computable_eq_lem_180 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {s J : α → ℕ}
    (hs : Computable s) (matrix_eq_zero_lem_168 : Computable J) : Computable fun x => linearRecurrenceDef_46 C (s x) (J x) :=
  computable_eq_lem_818 (hC.comp (matrix_eq_zero_lem_168.pair ((computable_eq_lem_1184 matrix_eq_zero_lem_168 matrix_eq_zero_lem_168).pair (hs.pair (Computable.const 0)))))
    (computable_eq_lem_1218 matrix_eq_zero_lem_168 matrix_eq_zero_lem_168)

private theorem computable_eq_lem_792 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r a J : α → ℕ}
    (hr : Computable r) (ha : Computable a) (matrix_eq_zero_lem_168 : Computable J) :
    Computable fun x => sumDef_258 C (r x) (a x) (J x) := by
  have hi : Computable fun p : α × ℕ => p.2 := Computable.snd
  have hJ' : Computable fun p : α × ℕ => J p.1 := matrix_eq_zero_lem_168.comp Computable.fst
  have hsum : Computable fun x => ∑ i ∈ range (r x + 1), linearRecurrenceDef_46 C i (J x) :=
    computable_sum_mem_lem_16 (t := fun x i => linearRecurrenceDef_46 C i (J x))
      (computable_eq_lem_180 hC hi hJ') (computable_eq_lem_1020 hr)
  exact computable_eq_lem_818
          (computable_eq_lem_1184 (Computable.const 3)
           (computable_eq_lem_818
            (computable_eq_lem_818 (Computable.const 4)
             (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 2) matrix_eq_zero_lem_168) matrix_eq_zero_lem_168)) hsum))
          (computable_eq_lem_1184 (computable_eq_lem_1020 matrix_eq_zero_lem_168)
           (computable_eq_lem_1218 (Computable.const 2) (computable_eq_lem_1020 ha)))

private theorem computable_eq_lem_618 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r A a b z : α → ℕ}
    (hr : Computable r) (hA : Computable A) (ha : Computable a) (hb : Computable b)
    (hz : Computable z) :
    Computable fun x => absDef_404 C (r x) (A x) (a x) (b x) (z x) :=
  computable_eq_lem_818
    (computable_eq_lem_818
     (computable_eq_lem_818
      (computable_eq_lem_792 hC hr ha (computable_eq_lem_1080 hr hA ha hb))
      (computable_eq_lem_1184 hz (computable_eq_lem_1218 (Computable.const 2) (computable_eq_lem_1020 ha))))
     (computable_eq_lem_1184
      (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 6) (computable_eq_lem_1020 hb))
       (computable_eq_lem_818 (computable_eq_lem_698 hr hA ha)
        (computable_eq_lem_1218 hr (computable_eq_lem_1080 hr hA ha hb)))) (computable_eq_lem_1020 ha)))
    (computable_eq_lem_1080 hr hA ha hb)

private theorem computable_eq_lem_1010 {n e H a b : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) (ha : Computable a) (hb : Computable b) :
    Computable fun x => polynomialRingsDef_120 (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      polynomialRingsDef_120 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have matrixLinearDef_936 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have coreArithmeticDef_2204 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := matrixLinearDef_936.comp mt
    have log_sum_prod_exists_lem := g1.comp mt
    have abelian_heights_eq_lem_2914 := g2.comp mt
    have val_fld_1812 := coreArithmeticDef_2204.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := matrixLinearDef_936.comp st
    have s2 := g1.comp st
    have witt_subspace_eq_lem_2272 := g2.comp st
    have witt_subspace_eq_lem_3180 := coreArithmeticDef_2204.comp st
    have witt_subspace_le_lem_560 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine core_arithmetic_eq_of_computable_lem_10
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => polynomialRingsDef_120 n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.1)
      (m := fun n x => (x.1, linearRecurrenceDef_226 (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        4 * (x.2.2.2 + 1) * absDef_416 (n + 1) 2 x.1 (linearRecurrenceDef_226 (n + 1) x.1 x.2.1) x.2.2.1 +
        4 * (x.2.2.2 + 1) * absDef_416 (n + 1) 2 (linearRecurrenceDef_164 x.1)
          (absDef_102 n x.1 (linearRecurrenceDef_226 (n + 1) x.1 x.2.1)) x.2.2.1 +
        linearRecurrenceDef_214 x.1 (4 * x.2.2.2 + 3))
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g1
    · exact Computable.pair m1
              (Computable.pair (computable_eq_lem_424 (computable_eq_lem_1020 m0) m1 log_sum_prod_exists_lem)
               (Computable.pair abelian_heights_eq_lem_2914
                (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 4) val_fld_1812) (Computable.const 3))))
    · exact computable_eq_lem_818
              (computable_eq_lem_818
               (computable_eq_lem_818 witt_subspace_le_lem_560
                (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 4) (computable_eq_lem_1020 witt_subspace_eq_lem_3180))
                 (computable_eq_lem_906 (computable_eq_lem_1020 s0) (Computable.const 2) s1
                  (computable_eq_lem_424 (computable_eq_lem_1020 s0) s1 s2) witt_subspace_eq_lem_2272)))
               (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 4) (computable_eq_lem_1020 witt_subspace_eq_lem_3180))
                (computable_eq_lem_906 (computable_eq_lem_1020 s0) (Computable.const 2)
                 (computable_eq_lem_622 s1)
                 (computable_eq_lem_256 s0 s1 (computable_eq_lem_424 (computable_eq_lem_1020 s0) s1 s2))
                 witt_subspace_eq_lem_2272)))
              (computable_eq_lem_810 s1
               (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 4) witt_subspace_eq_lem_3180) (Computable.const 3)))
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

private theorem computable_eq_lem_1340 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {n e H a b : α → ℕ}
    (hn : Computable n) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hb : Computable b) : Computable fun x => absDef_212 C (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      absDef_212 C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have matrixLinearDef_936 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have coreArithmeticDef_2204 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := matrixLinearDef_936.comp mt
    have log_sum_prod_exists_lem := g1.comp mt
    have abelian_heights_eq_lem_2914 := g2.comp mt
    have val_fld_1812 := coreArithmeticDef_2204.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := matrixLinearDef_936.comp st
    have s2 := g1.comp st
    have witt_subspace_eq_lem_2272 := g2.comp st
    have witt_subspace_eq_lem_3180 := coreArithmeticDef_2204.comp st
    have witt_subspace_le_lem_560 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine core_arithmetic_eq_of_computable_lem_10
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => absDef_212 C n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun _ => 0)
      (m := fun n x => (x.1, linearRecurrenceDef_226 (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        absDef_556 (n + 1) 2 x.1 (linearRecurrenceDef_226 (n + 1) x.1 x.2.1) x.2.2.1
          (polynomialRingsDef_120 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        absDef_556 (n + 1) 2 (linearRecurrenceDef_164 x.1)
          (absDef_102 n x.1 (linearRecurrenceDef_226 (n + 1) x.1 x.2.1)) x.2.2.1
          (polynomialRingsDef_120 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        absDef_404 C x.1 (x.1 + 1) x.2.2.1 (4 * x.2.2.2 + 3)
          (polynomialRingsDef_120 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        (x.1 + 1) ^ (n + 1) * linearRecurrenceDef_226 (n + 1) x.1 x.2.1 + 2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair m1
              (Computable.pair (computable_eq_lem_424 (computable_eq_lem_1020 m0) m1 log_sum_prod_exists_lem)
               (Computable.pair abelian_heights_eq_lem_2914
                (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 4) val_fld_1812) (Computable.const 3))))
    · exact computable_eq_lem_818
              (computable_eq_lem_818
               (computable_eq_lem_818
                (computable_eq_lem_818
                 (computable_eq_lem_818 witt_subspace_le_lem_560
                  (computable_eq_lem_254 (computable_eq_lem_1020 s0) (Computable.const 2) s1
                   (computable_eq_lem_424 (computable_eq_lem_1020 s0) s1 s2) witt_subspace_eq_lem_2272
                   (computable_eq_lem_1010 (computable_eq_lem_1020 s0) s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180)))
                 (computable_eq_lem_254 (computable_eq_lem_1020 s0) (Computable.const 2)
                  (computable_eq_lem_622 s1)
                  (computable_eq_lem_256 s0 s1 (computable_eq_lem_424 (computable_eq_lem_1020 s0) s1 s2))
                  witt_subspace_eq_lem_2272 (computable_eq_lem_1010 (computable_eq_lem_1020 s0) s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180)))
                (computable_eq_lem_618 hC s1 (computable_eq_lem_1020 s1) witt_subspace_eq_lem_2272
                 (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 4) witt_subspace_eq_lem_3180) (Computable.const 3))
                 (computable_eq_lem_1010 (computable_eq_lem_1020 s0) s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180)))
               (computable_eq_lem_1218 (computable_eq_lem_1184 (computable_eq_lem_1020 s1) (computable_eq_lem_1020 s0))
                (computable_eq_lem_424 (computable_eq_lem_1020 s0) s1 s2))) (Computable.const 2)
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

theorem computable_eq_lem_914 : IsComputableEqPred90 := by
  intro C hC
  have q0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have witt_subspace_eq_lem_336 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have core_arithmetic_exists_lem_182 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have matrix_linear_ne_zero_lem_334 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have core_arithmetic_exists_lem_1208 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1 :=
    Computable.fst.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have polynomial_rings_eq_lem_2634 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2 :=
    Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact computable_eq_lem_818
          (computable_eq_lem_1340 hC q0 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 core_arithmetic_exists_lem_1208
           (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 3) polynomial_rings_eq_lem_2634) (Computable.const 2)))
          (computable_eq_lem_1184
           (computable_eq_lem_1020
            (computable_eq_lem_1218
             (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 6) q0) (computable_eq_lem_1020 polynomial_rings_eq_lem_2634))
             (computable_eq_lem_1184 (Computable.const 4)
              (computable_eq_lem_1218 matrix_linear_ne_zero_lem_334
               (computable_eq_lem_1010 q0 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 core_arithmetic_exists_lem_1208
                (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 3) polynomial_rings_eq_lem_2634) (Computable.const 2)))))))
           (computable_eq_lem_1020 core_arithmetic_exists_lem_1208))

end Corollaries.ArtinGaloisNs2296
