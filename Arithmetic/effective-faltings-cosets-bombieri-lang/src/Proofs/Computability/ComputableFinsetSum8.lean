module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

namespace AuxNs3019.AuxNs5030

open Finset

variable {α : Type}

private def auxDef_2242 (m : ℕ → α → α) (n : ℕ) (x : α) : ℕ → α
  | 0 => x
  | k + 1 => m (n - 1 - k) (auxDef_2242 m n x k)

private def auxDef_5279 (g : α → ℕ) (m : ℕ → α → α) (step : ℕ → α → ℕ → ℕ) (n : ℕ) (x : α) :
    ℕ → ℕ
  | 0 => g (auxDef_2242 m n x n)
  | j + 1 => step j (auxDef_2242 m n x (n - 1 - j)) (auxDef_5279 g m step n x j)

private theorem aux_eq_lem_9437 (m : ℕ → α → α) {n j : ℕ} (x : α) (hj : j + 1 ≤ n) :
    auxDef_2242 m n x (n - j) = m j (auxDef_2242 m n x (n - 1 - j)) := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - 1 - j, by omega⟩
  rw [hk, auxDef_2242, show n - 1 - k = j by omega, show n - 1 - j = k by omega]

private theorem aux_le_lem_6434 {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) (n : ℕ) (x : α) :
    ∀ j, j ≤ n → auxDef_5279 g m step n x j = f j (auxDef_2242 m n x (n - j))
  | 0, _ => by rw [auxDef_5279, h0, Nat.sub_zero]
  | j + 1, hj => by
    rw [auxDef_5279, aux_le_lem_6434 h0 hs n x j (by omega), aux_eq_lem_9437 m x hj, hs,
      show n - (j + 1) = n - 1 - j by omega]

variable [Primcodable α]

private theorem computable_lem_229 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_lem_529 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_787 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_lem_229.to_comp.comp hf hg

private theorem computable_lem_142 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_lem_655 {f : α → ℕ} (hf : Computable f) : Computable fun a => f a + 1 :=
  computable_lem_529 hf (Computable.const 1)

private theorem computable_sum_mem_lem_3 {t : α → ℕ → ℕ} (ht : Computable fun p : α × ℕ => t p.1 p.2)
    {r : α → ℕ} (hr : Computable r) : Computable fun a => ∑ i ∈ range (r a), t a i := by
  refine (Computable.nat_rec (f := r) (g := fun _ => 0) (h := fun a q => q.2 + t a q.1) hr
    (Computable.const 0) (computable_lem_529 (Computable.snd.comp Computable.snd)
      (ht.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro a
  dsimp only
  induction r a with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]

private theorem computable_lem_304 {m : ℕ → α → α}
    (hm : Computable fun p : ℕ × α => m p.1 p.2) :
    Computable fun q : (ℕ × α) × ℕ => auxDef_2242 m q.1.1 q.1.2 q.2 := by
  have aux_sym_1323 : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have aux_sym_1492 : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.2 := Computable.snd
  have hd := computable_lem_142 (computable_lem_142 (Computable.fst.comp (Computable.fst.comp r1))
    (Computable.const 1)) (Computable.fst.comp r2)
  have hnext := hm.comp (hd.pair (Computable.snd.comp r2))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2) (g := fun q => q.1.2)
    (h := fun q p => m (q.1.1 - 1 - p.1) p.2) aux_sym_1492 (Computable.snd.comp aux_sym_1323) hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (m (n - 1 - k)) ih

private theorem computable_lem_325 {g : α → ℕ} {m : ℕ → α → α} {step : ℕ → α → ℕ → ℕ}
    (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (aux_sym_5024 : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) :
    Computable fun q : (ℕ × α) × ℕ => auxDef_5279 g m step q.1.1 q.1.2 q.2 := by
  have hA := computable_lem_304 hm
  have aux_sym_1323 : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have aux_sym_1492 : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.2 := Computable.snd
  have h_step_44675 := Computable.fst.comp r1
  have h_step_41007 := Computable.fst.comp r2
  have hbase := hg.comp (hA.comp (aux_sym_1323.pair (Computable.fst.comp aux_sym_1323)))
  have hd := computable_lem_142 (computable_lem_142 (Computable.fst.comp h_step_44675) (Computable.const 1)) h_step_41007
  have hnext := aux_sym_5024.comp (h_step_41007.pair ((hA.comp (h_step_44675.pair hd)).pair (Computable.snd.comp r2)))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2)
    (g := fun q => g (auxDef_2242 m q.1.1 q.1.2 q.1.1))
    (h := fun q p => step p.1 (auxDef_2242 m q.1.1 q.1.2 (q.1.1 - 1 - p.1)) p.2) aux_sym_1492
    hbase hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step k (auxDef_2242 m n x (n - 1 - k))) ih

private theorem computable_lem_110 {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (aux_sym_5024 : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) :
    Computable fun p : ℕ × α => f p.1 p.2 := by
  have aux_sym_8526 : Computable fun p : ℕ × α => p := Computable.id
  have hfst : Computable fun p : ℕ × α => p.1 := Computable.fst
  refine ((computable_lem_325 hg hm aux_sym_5024).comp (aux_sym_8526.pair hfst)).of_eq fun p => ?_
  change auxDef_5279 g m step p.1 p.2 p.1 = f p.1 p.2
  rw [aux_le_lem_6434 h0 hs p.1 p.2 p.1 le_rfl, Nat.sub_self, auxDef_2242]

private theorem computable_lem_261 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => auxDef_13239 (n x) (e x) (H x) :=
  computable_lem_807 (computable_lem_787 (Computable.const 2) (computable_lem_787 (computable_lem_655 he) hn))
    (computable_lem_807 (computable_lem_787 (computable_lem_655 he) hn) hH)

private theorem computable_lem_440 {e : α → ℕ} (he : Computable e) :
    Computable fun x => auxDef_2175 (e x) :=
  computable_lem_529 (computable_lem_807 (computable_lem_807 (Computable.const 2) he) he) he

private theorem computable_lem_306 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => auxDef_10940 (n x) (e x) (H x) :=
  computable_lem_787
    (computable_lem_807
     (computable_lem_807
      (computable_lem_807 (computable_lem_655 (computable_lem_807 (Computable.const 2) he))
       (computable_lem_787
        (computable_lem_655 (computable_lem_807 (computable_lem_807 (Computable.const 2) he) he)) hn))
      (computable_lem_655 he)) hH) (computable_lem_655 (computable_lem_807 (Computable.const 2) he))

private theorem computable_lem_397 {e : α → ℕ} (he : Computable e) :
    Computable fun x => auxDef_10125 (e x) :=
  computable_lem_529 (computable_lem_440 he) he

private theorem computable_lem_150 {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => auxDef_2278 (n x) (e x) (H x) :=
  computable_lem_807 (computable_lem_807 (computable_lem_787 (computable_lem_655 he) hn) hH)
    (computable_lem_306 hn he hH)

private theorem computable_lem_270 {s e : α → ℕ} (hs : Computable s) (he : Computable e) :
    Computable fun x => auxDef_14080 (s x) (e x) :=
  computable_lem_807 hs (computable_lem_440 he)

private theorem computable_lem_47 {s n e H : α → ℕ} (hs : Computable s) (hn : Computable n)
    (he : Computable e) (hH : Computable H) :
    Computable fun x => auxDef_8718 (s x) (n x) (e x) (H x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      auxDef_8718 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have aux_sym_6713 : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := aux_sym_6713.comp mt
    have aux_sym_1112 := g1.comp mt
    have aux_sym_9946 := g2.comp mt
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have s1 := aux_sym_6713.comp st
    have s2 := g1.comp st
    have aux_sym_7098 := g2.comp st
    have aux_sym_9858 : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    refine computable_lem_110
      (f := fun s (x : ℕ × ℕ × ℕ) => auxDef_8718 s x.1 x.2.1 x.2.2)
      (g := fun x => x.2.2)
      (m := fun _ x => (x.1, x.2.1, auxDef_13239 (x.1 + 1) x.2.1 x.2.2))
      (step := fun _ x v => (auxDef_2175 x.2.1 + 1) ^ x.1 *
        auxDef_10940 x.1 x.2.1 (auxDef_13239 (x.1 + 1) x.2.1 x.2.2) * v + x.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair m1
              (Computable.pair aux_sym_1112 (computable_lem_261 (computable_lem_655 m1) aux_sym_1112 aux_sym_9946))
    · exact computable_lem_529
              (computable_lem_807
               (computable_lem_807 (computable_lem_787 (computable_lem_655 (computable_lem_440 s2)) s1)
                (computable_lem_306 s1 s2
                 (computable_lem_261 (computable_lem_655 s1) s2 aux_sym_7098))) aux_sym_9858) aux_sym_7098
  exact base.comp (hs.pair (hn.pair (he.pair hH)))

private theorem computable_lem_100 {n e : α → ℕ} (hn : Computable n) (he : Computable e) :
    Computable fun x => auxDef_4184 (n x) (e x) :=
  computable_lem_807 (computable_lem_787 (Computable.const 2) hn) (computable_lem_655 he)

private theorem computable_lem_160 {n E aux_sym_7051 e a : α → ℕ} (hn : Computable n)
    (hE : Computable E) (h_step_51876 : Computable aux_sym_7051) (he : Computable e) (ha : Computable a) :
    Computable fun x => auxDef_8162 (n x) (E x) (aux_sym_7051 x) (e x) (a x) :=
  computable_lem_529
    (computable_lem_529
     (computable_lem_529 h_step_51876
      (computable_lem_807 (computable_lem_807 (Computable.const 2) he) (computable_lem_100 hn hE)))
     (computable_lem_100 hn hE))
    (computable_lem_807 (computable_lem_807 (Computable.const 2) he)
     (computable_lem_655 (computable_lem_807 (computable_lem_655 ha) (computable_lem_655 hE))))

private theorem computable_lem_253 {n E aux_sym_7051 a z : α → ℕ} (hn : Computable n)
    (hE : Computable E) (h_step_51876 : Computable aux_sym_7051) (ha : Computable a) (hz : Computable z) :
    Computable fun x => auxDef_6288 (n x) (E x) (aux_sym_7051 x) (a x) (z x) :=
  computable_lem_655
    (computable_lem_529 (computable_lem_787 hz (computable_lem_655 ha))
     (computable_lem_807 (computable_lem_807 (computable_lem_787 (computable_lem_655 hE) hn) h_step_51876)
      (computable_lem_787 (Computable.const 2) hE)))

private theorem computable_lem_581 {n s e H a : α → ℕ} (hn : Computable n) (hs : Computable s)
    (he : Computable e) (hH : Computable H) (ha : Computable a) :
    Computable fun x => auxDef_10225 (n x) (s x) (e x) (H x) (a x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      auxDef_10225 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have aux_sym_6713 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have aux_sym_8244 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := aux_sym_6713.comp mt
    have aux_sym_1112 := g1.comp mt
    have aux_sym_9946 := g2.comp mt
    have aux_sym_3185 := aux_sym_8244.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := aux_sym_6713.comp st
    have s2 := g1.comp st
    have aux_sym_7098 := g2.comp st
    have aux_sym_9858 := aux_sym_8244.comp st
    have aux_sym_4813 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_lem_110
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => auxDef_10225 n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.2.1)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2))
      (step := fun n x v => v +
        x.1 * auxDef_8162 n (auxDef_14080 x.1 x.2.1) (auxDef_8718 x.1 n x.2.1 x.2.2.1) x.2.1
          x.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair (computable_lem_807 m1 (computable_lem_655 aux_sym_1112))
              (Computable.pair aux_sym_1112 (Computable.pair aux_sym_9946 aux_sym_3185))
    · exact computable_lem_529 aux_sym_4813
              (computable_lem_807 s1
               (computable_lem_160 s0 (computable_lem_270 s1 s2)
                (computable_lem_47 s1 s0 s2 aux_sym_7098) s2 aux_sym_9858))
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair ha))))

private theorem computable_lem_143 {n s e H a z : α → ℕ} (hn : Computable n)
    (hs : Computable s) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hz : Computable z) :
    Computable fun x => auxDef_13697 (n x) (s x) (e x) (H x) (a x) (z x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      auxDef_13697 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    have aux_sym_6713 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have aux_sym_8244 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have aux_sym_10718 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := aux_sym_6713.comp mt
    have aux_sym_1112 := g1.comp mt
    have aux_sym_9946 := g2.comp mt
    have aux_sym_3185 := aux_sym_8244.comp mt
    have aux_sym_8362 := aux_sym_10718.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := aux_sym_6713.comp st
    have s2 := g1.comp st
    have aux_sym_7098 := g2.comp st
    have aux_sym_9858 := aux_sym_8244.comp st
    have aux_sym_4813 := aux_sym_10718.comp st
    have aux_sym_2697 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_lem_110
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        auxDef_13697 n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (g := fun _ => 0)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      (step := fun n x v => v +
        auxDef_6288 n (auxDef_14080 x.1 x.2.1) (auxDef_8718 x.1 n x.2.1 x.2.2.1)
          x.2.2.2.1 x.2.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair (computable_lem_807 m1 (computable_lem_655 aux_sym_1112))
              (Computable.pair aux_sym_1112 (Computable.pair aux_sym_9946 (Computable.pair aux_sym_3185 aux_sym_8362)))
    · exact computable_lem_529 aux_sym_2697
              (computable_lem_253 s0 (computable_lem_270 s1 s2)
               (computable_lem_47 s1 s0 s2 aux_sym_7098) aux_sym_9858 aux_sym_4813)
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair (ha.pair hz)))))

private theorem computable_lem_452 {r A a : α → ℕ} (hr : Computable r) (hA : Computable A)
    (ha : Computable a) : Computable fun x => auxDef_12113 (r x) (A x) (a x) :=
  computable_lem_807 hr
    (computable_lem_807 (computable_lem_807 (computable_lem_807 (Computable.const 2) hr) (computable_lem_655 ha))
     (computable_lem_655
      (computable_lem_529
       (computable_lem_807 (Computable.const 3)
        (computable_lem_529 (computable_lem_529 (computable_lem_655 hr) hA)
         (computable_lem_529 (computable_lem_655 (Computable.const 1)) (Computable.const 2))))
       (computable_lem_807
        (computable_lem_807 (Computable.const 2) (computable_lem_787 hr (Computable.const 2)))
        (computable_lem_529 (Computable.const 2) hA)))))

private theorem computable_lem_523 {r b : α → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable fun x => auxDef_12503 (r x) (b x) :=
  computable_lem_807 (computable_lem_807 (Computable.const 18) (computable_lem_655 hr)) (computable_lem_655 hb)

private theorem computable_lem_706 {r A a b : α → ℕ} (hr : Computable r)
    (hA : Computable A) (ha : Computable a) (hb : Computable b) :
    Computable fun x => auxDef_4090 (r x) (A x) (a x) (b x) :=
  computable_lem_655
    (computable_lem_807 (computable_lem_807 (Computable.const 6) (computable_lem_452 hr hA ha))
     (computable_lem_655 hb))

private theorem computable_lem_87 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {s J : α → ℕ}
    (hs : Computable s) (aux_sym_5952 : Computable J) : Computable fun x => auxDef_3205 C (s x) (J x) :=
  computable_lem_529 (hC.comp (aux_sym_5952.pair ((computable_lem_787 aux_sym_5952 aux_sym_5952).pair (hs.pair (Computable.const 0)))))
    (computable_lem_807 aux_sym_5952 aux_sym_5952)

private theorem computable_lem_513 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r a J : α → ℕ}
    (hr : Computable r) (ha : Computable a) (aux_sym_5952 : Computable J) :
    Computable fun x => aux_sym_4215 C (r x) (a x) (J x) := by
  have hi : Computable fun p : α × ℕ => p.2 := Computable.snd
  have hJ' : Computable fun p : α × ℕ => J p.1 := aux_sym_5952.comp Computable.fst
  have hsum : Computable fun x => ∑ i ∈ range (r x + 1), auxDef_3205 C i (J x) :=
    computable_sum_mem_lem_3 (t := fun x i => auxDef_3205 C i (J x))
      (computable_lem_87 hC hi hJ') (computable_lem_655 hr)
  exact computable_lem_529
          (computable_lem_787 (Computable.const 3)
           (computable_lem_529
            (computable_lem_529 (Computable.const 4)
             (computable_lem_807 (computable_lem_807 (Computable.const 2) aux_sym_5952) aux_sym_5952)) hsum))
          (computable_lem_787 (computable_lem_655 aux_sym_5952)
           (computable_lem_807 (Computable.const 2) (computable_lem_655 ha)))

private theorem computable_lem_394 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r A a b z : α → ℕ}
    (hr : Computable r) (hA : Computable A) (ha : Computable a) (hb : Computable b)
    (hz : Computable z) :
    Computable fun x => auxDef_9796 C (r x) (A x) (a x) (b x) (z x) :=
  computable_lem_529
    (computable_lem_529
     (computable_lem_529
      (computable_lem_513 hC hr ha (computable_lem_706 hr hA ha hb))
      (computable_lem_787 hz (computable_lem_807 (Computable.const 2) (computable_lem_655 ha))))
     (computable_lem_787
      (computable_lem_807 (computable_lem_807 (Computable.const 6) (computable_lem_655 hb))
       (computable_lem_529 (computable_lem_452 hr hA ha)
        (computable_lem_807 hr (computable_lem_706 hr hA ha hb)))) (computable_lem_655 ha)))
    (computable_lem_706 hr hA ha hb)

private theorem computable_lem_648 {n e H a b : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) (ha : Computable a) (hb : Computable b) :
    Computable fun x => auxDef_1188 (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      auxDef_1188 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have aux_sym_6713 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have aux_sym_8244 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := aux_sym_6713.comp mt
    have aux_sym_1112 := g1.comp mt
    have aux_sym_9946 := g2.comp mt
    have aux_sym_3185 := aux_sym_8244.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := aux_sym_6713.comp st
    have s2 := g1.comp st
    have aux_sym_7098 := g2.comp st
    have aux_sym_9858 := aux_sym_8244.comp st
    have aux_sym_4813 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_lem_110
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => auxDef_1188 n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.1)
      (m := fun n x => (x.1, auxDef_13239 (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        4 * (x.2.2.2 + 1) * auxDef_10225 (n + 1) 2 x.1 (auxDef_13239 (n + 1) x.1 x.2.1) x.2.2.1 +
        4 * (x.2.2.2 + 1) * auxDef_10225 (n + 1) 2 (auxDef_10125 x.1)
          (auxDef_2278 n x.1 (auxDef_13239 (n + 1) x.1 x.2.1)) x.2.2.1 +
        auxDef_12503 x.1 (4 * x.2.2.2 + 3))
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g1
    · exact Computable.pair m1
              (Computable.pair (computable_lem_261 (computable_lem_655 m0) m1 aux_sym_1112)
               (Computable.pair aux_sym_9946
                (computable_lem_529 (computable_lem_807 (Computable.const 4) aux_sym_3185) (Computable.const 3))))
    · exact computable_lem_529
              (computable_lem_529
               (computable_lem_529 aux_sym_4813
                (computable_lem_807 (computable_lem_807 (Computable.const 4) (computable_lem_655 aux_sym_9858))
                 (computable_lem_581 (computable_lem_655 s0) (Computable.const 2) s1
                  (computable_lem_261 (computable_lem_655 s0) s1 s2) aux_sym_7098)))
               (computable_lem_807 (computable_lem_807 (Computable.const 4) (computable_lem_655 aux_sym_9858))
                (computable_lem_581 (computable_lem_655 s0) (Computable.const 2)
                 (computable_lem_397 s1)
                 (computable_lem_150 s0 s1 (computable_lem_261 (computable_lem_655 s0) s1 s2))
                 aux_sym_7098)))
              (computable_lem_523 s1
               (computable_lem_529 (computable_lem_807 (Computable.const 4) aux_sym_9858) (Computable.const 3)))
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

private theorem computable_lem_874 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {n e H a b : α → ℕ}
    (hn : Computable n) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hb : Computable b) : Computable fun x => auxDef_4746 C (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      auxDef_4746 C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have aux_sym_6713 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have aux_sym_8244 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := aux_sym_6713.comp mt
    have aux_sym_1112 := g1.comp mt
    have aux_sym_9946 := g2.comp mt
    have aux_sym_3185 := aux_sym_8244.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := aux_sym_6713.comp st
    have s2 := g1.comp st
    have aux_sym_7098 := g2.comp st
    have aux_sym_9858 := aux_sym_8244.comp st
    have aux_sym_4813 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_lem_110
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => auxDef_4746 C n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun _ => 0)
      (m := fun n x => (x.1, auxDef_13239 (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        auxDef_13697 (n + 1) 2 x.1 (auxDef_13239 (n + 1) x.1 x.2.1) x.2.2.1
          (auxDef_1188 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        auxDef_13697 (n + 1) 2 (auxDef_10125 x.1)
          (auxDef_2278 n x.1 (auxDef_13239 (n + 1) x.1 x.2.1)) x.2.2.1
          (auxDef_1188 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        auxDef_9796 C x.1 (x.1 + 1) x.2.2.1 (4 * x.2.2.2 + 3)
          (auxDef_1188 (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        (x.1 + 1) ^ (n + 1) * auxDef_13239 (n + 1) x.1 x.2.1 + 2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair m1
              (Computable.pair (computable_lem_261 (computable_lem_655 m0) m1 aux_sym_1112)
               (Computable.pair aux_sym_9946
                (computable_lem_529 (computable_lem_807 (Computable.const 4) aux_sym_3185) (Computable.const 3))))
    · exact computable_lem_529
              (computable_lem_529
               (computable_lem_529
                (computable_lem_529
                 (computable_lem_529 aux_sym_4813
                  (computable_lem_143 (computable_lem_655 s0) (Computable.const 2) s1
                   (computable_lem_261 (computable_lem_655 s0) s1 s2) aux_sym_7098
                   (computable_lem_648 (computable_lem_655 s0) s1 s2 aux_sym_7098 aux_sym_9858)))
                 (computable_lem_143 (computable_lem_655 s0) (Computable.const 2)
                  (computable_lem_397 s1)
                  (computable_lem_150 s0 s1 (computable_lem_261 (computable_lem_655 s0) s1 s2))
                  aux_sym_7098 (computable_lem_648 (computable_lem_655 s0) s1 s2 aux_sym_7098 aux_sym_9858)))
                (computable_lem_394 hC s1 (computable_lem_655 s1) aux_sym_7098
                 (computable_lem_529 (computable_lem_807 (Computable.const 4) aux_sym_9858) (Computable.const 3))
                 (computable_lem_648 (computable_lem_655 s0) s1 s2 aux_sym_7098 aux_sym_9858)))
               (computable_lem_807 (computable_lem_787 (computable_lem_655 s1) (computable_lem_655 s0))
                (computable_lem_261 (computable_lem_655 s0) s1 s2))) (Computable.const 2)
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

theorem aux_lem_22785 : computableDef_107 := by
  intro C hC
  have q0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have aux_sym_1323 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have aux_sym_1492 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have aux_sym_4257 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have aux_sym_9620 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1 :=
    Computable.fst.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have aux_sym_4065 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2 :=
    Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact computable_lem_529
          (computable_lem_874 hC q0 aux_sym_1323 aux_sym_1492 aux_sym_9620
           (computable_lem_529 (computable_lem_807 (Computable.const 3) aux_sym_4065) (Computable.const 2)))
          (computable_lem_787
           (computable_lem_655
            (computable_lem_807
             (computable_lem_807 (computable_lem_807 (Computable.const 6) q0) (computable_lem_655 aux_sym_4065))
             (computable_lem_787 (Computable.const 4)
              (computable_lem_807 aux_sym_4257
               (computable_lem_648 q0 aux_sym_1323 aux_sym_1492 aux_sym_9620
                (computable_lem_529 (computable_lem_807 (Computable.const 3) aux_sym_4065) (Computable.const 2)))))))
           (computable_lem_655 aux_sym_9620))

end AuxNs3019.AuxNs5030
