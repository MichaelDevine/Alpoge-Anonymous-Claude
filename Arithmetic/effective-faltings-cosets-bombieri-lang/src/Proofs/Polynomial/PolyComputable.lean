module
public import Proofs.NumberField.NumberFieldPolyLogLe6
public import Proofs.NumberField.NumberFieldValuationPoly8
public import Proofs.NumberField.NumberFieldValuationPoly16
public import Proofs.NumberField.NumberFieldValuationPoly9
public import Proofs.NumberField.NumberFieldValuationPoly11
public import Proofs.NumberField.NumberFieldPolyAlgHom9
public import Proofs.NumberField.NumberFieldPolyAlgHom11
public import Proofs.NumberField.NumberFieldPolyRingHomEq6
public import Proofs.NumberField.NumberFieldPolyIdealLe2
public import Proofs.NumberField.NumberFieldValuationPoly10
public import Proofs.NumberField.NumberFieldValuationPoly13
public import Proofs.NumberField.NumberFieldValuationPolyLe6
public import Proofs.NumberField.NumberFieldValuationPolyLe8

@[expose] public section

namespace AuxNs482

open aux_sym_4157 AuxNs3019 Polynomial

def auxDef_10738 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := A d 0 + 5

def auxDef_14053 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 20 * A d 3 + 100

def auxDef_12443 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 1000 * A d 49 + 5000

def auxDef_9542 (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  finsetSumDef_55 (auxDef_4879 (auxDef_14141 (auxDef_10738 A))) d k

def auxDef_1383 (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  finsetSumDef_91 (auxDef_14053 A) d k

def auxDef_1773 (A : ℕ → ℕ → ℕ) : ℕ := auxDef_14032 (auxDef_9542 A 1 3)

def auxDef_3352 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := auxDef_13885 (fun n => finsetSumDef_68 A 1 n 0) n

def auxDef_4862 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  auxDef_10949 (fun n => finsetSumDef_68 A 1 n 0) n

def auxDef_9824 (A : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  finsetSumDef_48 (auxDef_14053 A) k H

private theorem aux_lem_5142 {A : ℕ → ℕ → ℕ} (hA : auxDef_907 A) (d n : ℕ) {ε : ℝ}
    (h : 1 / ((n : ℝ) + 1) = ε) : aux_sym_6738 d ε (A d n) :=
  h ▸ hA d n

theorem aux_lem_17226 {a : ℕ → ℕ} (ha : ∀ d, aux_sym_6738 d 1 (a d)) : auxDef_13851 (fun d => a d + 5) := by
  intro d
  have h := aux_lem_26078 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem aux_lem_8724 {a : ℕ → ℕ} (ha : ∀ d, aux_sym_6738 d (1 / 4) (a d)) :
    auxDef_9162 (fun d => 20 * a d + 100) := by
  intro d
  have h := aux_lem_24429 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem aux_lem_15952 {a : ℕ → ℕ} (ha : ∀ d, aux_sym_6738 d (1 / 50) (a d)) :
    auxDef_5150 (fun d => 1000 * a d + 5000) := by
  intro d
  have h := aux_lem_33258 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

variable {A : ℕ → ℕ → ℕ}

theorem aux_lem_18828 (hA : auxDef_907 A) : auxDef_13851 (auxDef_10738 A) :=
  aux_lem_17226 (a := fun d => A d 0) fun d => aux_lem_5142 hA d 0 (by norm_num)

theorem aux_lem_7249 (hA : auxDef_907 A) : auxDef_9162 (auxDef_14053 A) :=
  aux_lem_8724 (a := fun d => A d 3) fun d => aux_lem_5142 hA d 3 (by norm_num)

theorem aux_lem_17699 (hA : auxDef_907 A) : auxDef_5150 (auxDef_12443 A) :=
  aux_lem_15952 (a := fun d => A d 49) fun d => aux_lem_5142 hA d 49 (by norm_num)

theorem aux_lem_3364 (hA : auxDef_907 A) :
    auxDef_6597 (auxDef_9542 A) :=
  aux_lem_15148
    (aux_lem_25579 (aux_lem_31642 (aux_lem_18828 hA)))

theorem aux_lem_29773 (hA : auxDef_907 A) :
    auxDef_8882 (auxDef_1383 A) :=
  aux_lem_33181 (aux_lem_7249 hA)

theorem aux_lem_17103 (hA : auxDef_907 A) : auxDef_2528 (auxDef_1773 A) :=
  aux_lem_22538 (aux_lem_3364 hA 1 3 le_rfl)

theorem aux_lem_15737 (hA : auxDef_907 A) :
    auxDef_9658 (finsetSumDef_68 A) := aux_lem_29462 hA

private theorem aux_lem_15959 (hA : auxDef_907 A) (n : ℕ) (hn : 3 ≤ n) :
    numberFieldPolyFinrankDef_22 1 n 1 (finsetSumDef_68 A 1 n 0) :=
  aux_lem_29462 hA 1 n 0 1 hn (by norm_num)

theorem aux_lem_18314 (hA : auxDef_907 A) : auxDef_10317 (auxDef_3352 A) :=
  aux_lem_33446 (c := fun n => finsetSumDef_68 A 1 n 0) (aux_lem_15959 hA)

theorem aux_lem_28608 (hA : auxDef_907 A) : auxDef_5987 (auxDef_4862 A) :=
  aux_lem_14971 (c := fun n => finsetSumDef_68 A 1 n 0) (aux_lem_15959 hA)

theorem aux_lem_12261 (hA : auxDef_907 A) :
    auxDef_1324 (auxDef_9824 A) :=
  aux_lem_18153 (aux_lem_7249 hA)

private theorem computable_lem_388 (hA : Computable₂ A) (n : ℕ) : Computable fun d => A d n :=
  hA.comp Computable.id (Computable.const n)

theorem computable_lem_535 (hA : Computable₂ A) : Computable (auxDef_10738 A) :=
  Primrec.nat_add.to_comp.comp (computable_lem_388 hA 0) (Computable.const 5)

theorem computable_lem_380 (hA : Computable₂ A) : Computable (auxDef_14053 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 20) (computable_lem_388 hA 3)) (Computable.const 100)

theorem computable_lem_221 (hA : Computable₂ A) : Computable (auxDef_12443 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 1000) (computable_lem_388 hA 49))
    (Computable.const 5000)

theorem computable_lem_19 (hA : Computable₂ A) :
    Computable₂ (auxDef_9542 A) :=
  computable_lem_658
    (computable_lem_240 (computable_lem_108 (computable_lem_535 hA)))

theorem computable_lem_332 (hA : Computable₂ A) :
    Computable₂ (auxDef_1383 A) :=
  computable_lem_587 (computable_lem_380 hA)

theorem computable_lem_470 (hA : Computable₂ A) :
    Computable fun n => finsetSumDef_68 A 1 n 0 := by
  have h : Computable fun n : ℕ => (fun p : ℕ × ℕ × ℕ => finsetSumDef_68 A p.1 p.2.1 p.2.2)
      ((1 : ℕ), n, (0 : ℕ)) :=
    (computable_lem_322 hA).comp
      ((Computable.const (1 : ℕ)).pair (Computable.id.pair (Computable.const (0 : ℕ))))
  exact h

theorem computable_lem_242 (hA : Computable₂ A) : Computable (auxDef_3352 A) :=
  computable_lem_130 (computable_lem_470 hA)

theorem computable_lem_72 (hA : Computable₂ A) : Computable (auxDef_4862 A) :=
  computable_lem_735 (computable_lem_470 hA)

theorem computable_lem_137 (hA : Computable₂ A) :
    Computable₂ (auxDef_9824 A) :=
  computable_lem_260 (computable_lem_380 hA)

theorem aux_lem_25024 : auxDef_9674 := fun h d => by
  obtain ⟨a, ha⟩ := aux_exists_lem_216 h
  exact ⟨_, aux_lem_17226 ha d⟩

theorem aux_lem_9009 : auxDef_5023 := fun hU => by
  obtain ⟨A, hA⟩ := aux_exists_lem_388 hU
  exact ⟨fun d k hk => ⟨_, aux_lem_29773 hA d k hk⟩,
    fun d k hk => ⟨_, aux_lem_3364 hA d k hk⟩⟩

theorem aux_lem_9923 : auxDef_13843 := fun hU => by
  obtain ⟨A, hA⟩ := aux_exists_lem_388 hU
  exact ⟨_, aux_lem_17103 hA⟩

theorem aux_lem_20584 : auxDef_514 := fun hU d n ε hn hε => by
  obtain ⟨A, hA⟩ := aux_exists_lem_388 hU
  refine ⟨_, aux_lem_29462 hA d n ⌈1 / ε⌉₊ ε hn ?_⟩
  have hN : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (⌈1 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hN hε.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem aux_lem_32436 : auxDef_9057 := fun hU n hn => by
  obtain ⟨A, hA⟩ := aux_exists_lem_388 hU
  exact ⟨_, aux_lem_18314 hA n hn⟩

theorem aux_lem_19045 : auxDef_12997 := fun hU n hn => by
  obtain ⟨A, hA⟩ := aux_exists_lem_388 hU
  exact ⟨_, aux_lem_28608 hA n hn⟩

theorem aux_lem_17802 : auxDef_13384 := fun hU => by
  obtain ⟨A, hA⟩ := aux_exists_lem_388 hU
  exact aux_lem_3822 (aux_lem_12261 hA)

theorem aux_lem_7360 : auxDef_12174 := fun h d => by
  obtain ⟨a, ha⟩ := aux_exists_lem_216 h
  exact ⟨_, aux_lem_15952 ha d⟩

end AuxNs482
