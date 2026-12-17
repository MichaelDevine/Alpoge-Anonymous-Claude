import Proofs.Valuation.ValuationDerivationPoly14

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
local notation "ι" => algebraMap K F
local notation "A" => aux_sym_3833 K t
local notation "T" => aux_decl_268 K t

def aux_sym_6 (g : A) : ℝ := aux_sym_344 K t g
def aux_sym_4202 (k : ℕ) (g : A) : Prop := (g : F) ∈ AuxNs1678 K t k
def aux_sym_5653 (c : K) (h : ‖c‖ ≤ 1) : A := ⟨ι c, (aux_eq_lem_7830 c).le.trans h⟩
variable {f g c : aux_sym_3833 K t} {r s : ℝ} {j k : ℕ}
theorem of_norm_lem_8 (c : K) (h : ‖c‖ ≤ 1) : aux_sym_10149 (aux_sym_5653 c h : A) := ⟨c, rfl⟩
theorem norm_eq_lem_38 (c : K) (h : ‖c‖ ≤ 1) : aux_sym_6 (aux_sym_5653 c h : A) = ‖c‖ := aux_eq_lem_7830 c
theorem aux_sym_3290 (g : A) : 0 ≤ aux_sym_6 g := aux_le_lem_6822 _
theorem aux_lem_8509 (g : A) : aux_sym_6 g ≤ 1 := g.2
theorem aux_eq_lem_4886 : aux_sym_6 (1 : A) = 1 := aux_eq_lem_11652
theorem aux_sym_7391 : aux_sym_6 (0 : A) = 0 := aux_lem_1131
theorem aux_eq_lem_9090 (g : A) : aux_sym_6 (-g) = aux_sym_6 g := aux_eq_lem_8006 _
theorem aux_lem_21375 (g : A) (n : ℕ) : aux_sym_6 (g ^ n) = aux_sym_6 g ^ n := aux_eq_lem_1220 _ n
theorem aux_sym_10510 (h : g ≠ 0) : 0 < aux_sym_6 g := lt_of_not_ge fun a => h (Subtype.ext (aux_eq_zero_lem_688 a))
theorem aux_ne_zero_lem_888 (h : 0 < aux_sym_6 g) : g ≠ 0 := by rintro rfl; exact h.ne' aux_sym_7391
theorem aux_lem_30898 (f g : A) : aux_sym_6 (f * g) ≤ aux_sym_6 f * aux_sym_6 g := aux_lem_7907 _ _
theorem aux_le_lem_6500 (f g : A) : aux_sym_6 (f * g) ≤ aux_sym_6 f := (aux_lem_30898 f g).trans (mul_le_of_le_one_right (aux_sym_3290 f) (aux_lem_8509 g))
theorem aux_le_lem_6008 (f g : A) : aux_sym_6 (f * g) ≤ aux_sym_6 g := mul_comm g f ▸ aux_le_lem_6500 g f
theorem aux_lem_11114 (a : aux_sym_6 f ≤ r) (b : aux_sym_6 g ≤ r) : aux_sym_6 (f + g) ≤ r := ad a b
theorem aux_lt_lem_234 (a : aux_sym_6 f < r) (b : aux_sym_6 g < r) : aux_sym_6 (f + g) < r := aux_sym_7403 a b
theorem aux_le_lem_8268 (a : aux_sym_6 f ≤ r) (b : aux_sym_6 g ≤ r) : aux_sym_6 (f - g) ≤ r := aux_sym_6682 a b
theorem aux_lt_lem_538 (a : aux_sym_6 f < r) (b : aux_sym_6 g < r) : aux_sym_6 (f - g) < r := aux_sym_5164 a b
theorem aux_eq_lem_6371 (a : aux_sym_6 (f - g) < aux_sym_6 g) : aux_sym_6 f = aux_sym_6 g := by
  refine le_antisymm (by simpa using aux_lem_11114 a.le (le_refl (aux_sym_6 g))) (le_of_not_gt fun b => ?_)
  simpa using aux_lt_lem_538 b a
theorem aux_sym_10149.aux_lem_30898 (h : aux_sym_10149 c) (g : A) : aux_sym_6 (c * g) = aux_sym_6 c * aux_sym_6 g := by
  obtain ⟨k, e⟩ := h
  show aux_sym_344 K t (c * g) = aux_sym_344 K t c * aux_sym_344 K t g
  rw [e, aux_eq_lem_8588, aux_eq_lem_7830]
theorem aux_sym_10149.aux_sym_117 (h : aux_sym_10149 c) (h0 : c ≠ 0) (a : aux_sym_6 g < 1) : aux_sym_6 (c * g) < aux_sym_6 c := by
  rw [h.aux_lem_30898]; exact mul_lt_of_lt_one_right (aux_sym_10510 h0) a
theorem aux_sym_10149.aux_sym_9148 (h : aux_sym_10149 c) (a : aux_sym_6 (c * g) < aux_sym_6 c) : aux_sym_6 g < 1 := by
  rw [h.aux_lem_30898] at a; exact lt_of_not_ge fun b => a.not_ge (le_mul_of_one_le_right (aux_sym_3290 c) b)
theorem aux_sym_10149.aux_sym_191 (a : aux_sym_10149 f) : aux_sym_10149 (-f) := by obtain ⟨c, a⟩ := a; exact ⟨-c, by simp [a]⟩
theorem aux_sym_10149.aux_sym_256 : aux_sym_10149 (0 : A) := ⟨0, by simp⟩
theorem aux_sym_10149.aux_sym_121 (n : ℕ) [n.AtLeastTwo] : aux_sym_10149 (OfNat.ofNat n : A) :=
  ⟨OfNat.ofNat n, by rw [map_ofNat]; exact map_ofNat (aux_sym_3833 K t).subtype n⟩
theorem norm_eq_lem_82 : aux_sym_6 (2 : A) = ‖(2 : K)‖ := by
  rw [← norm_eq_lem_145 (t := t)]; exact congrArg _ (map_ofNat (aux_sym_3833 K t).subtype 2)
theorem aux_sym_4817 (g : A) : ∃ c : A, aux_sym_10149 c ∧ aux_sym_6 c = aux_sym_6 g := by
  obtain ⟨c, e⟩ := aux_sym_1051 (K := K) (t := t) g
  exact ⟨aux_sym_5653 c (e ▸ g.2), of_norm_lem_8 _ _, (norm_eq_lem_38 _ _).trans e.symm⟩
theorem aux_lem_11678 (f g : A) : ∃ c : A, aux_sym_10149 c ∧ aux_sym_6 c = max (aux_sym_6 f) (aux_sym_6 g) := by
  rcases max_choice (aux_sym_6 f) (aux_sym_6 g) with a | a <;> rw [a] <;> exact aux_sym_4817 _
theorem aux_sym_10149.aux_sym_148 (h : aux_sym_10149 c) (a : aux_sym_6 g ≤ aux_sym_6 c) : ∃ r, g = c * r ∧ (aux_sym_10149 g → aux_sym_10149 r) ∧ ∀ k, aux_sym_4202 k g → aux_sym_4202 k r := by
  rcases eq_or_ne c 0 with rfl | h0
  · have : g = 0 := Subtype.ext (aux_eq_zero_lem_688 (a.trans aux_sym_7391.le))
    exact ⟨g, by rw [this, mul_zero], id, fun _ => id⟩
  have p := aux_sym_10510 h0
  obtain ⟨k, e⟩ := h
  have e' : aux_sym_6 c = ‖k‖ := by rw [aux_sym_6, e, aux_eq_lem_7830]
  have aux_sym_5270 : ι k ≠ 0 := e ▸ fun z => h0 (Subtype.ext z)
  refine ⟨⟨g / ι k, ?_⟩, Subtype.ext ?_, fun ⟨b, hb⟩ => ⟨b / k, ?_⟩, fun _ h => AuxNs1678.aux_decl_448 h k⟩
  · show aux_sym_344 K t _ ≤ 1
    rw [aux_eq_lem_6719, ← e', div_le_one p]; exact a
  · show (g : F) = c * (g / ι k)
    rw [e, mul_div_cancel₀ _ aux_sym_5270]
  · show (g : F) / ι k = _
    rw [hb, map_div₀]
theorem aux_sym_10149.aux_sym_196 [IsAlgClosed K] (h : aux_sym_10149 c) {n : ℕ} (hn : 0 < n) : ∃ r : A, aux_sym_10149 r ∧ r ^ n = c := by
  obtain ⟨k, e⟩ := h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq k hn
  have : ‖b‖ ^ n ≤ 1 := by rw [← norm_pow, hb, ← aux_eq_lem_7830 (t := t), ← e]; exact c.2
  refine ⟨aux_sym_5653 b ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this), of_norm_lem_8 _ _, Subtype.ext ?_⟩
  show (ι b) ^ n = c
  rw [← map_pow, hb, e]
theorem aux_sym_4202.aux_decl_458 (h : aux_sym_10149 c) : aux_sym_4202 0 c := by obtain ⟨k, e⟩ := h; rw [aux_sym_4202, e]; exact AuxNs1678.c k
theorem aux_sym_4202.aux_decl_268 : aux_sym_4202 1 T := AuxNs1678.aux_decl_268
theorem aux_sym_4202.mono (a : aux_sym_4202 j g) (e : j ≤ k) : aux_sym_4202 k g := AuxNs1678.mono a e
theorem aux_sym_4202.add (a : aux_sym_4202 j f) (b : aux_sym_4202 k g) : aux_sym_4202 (max j k) (f + g) := AuxNs1678.add a b
theorem aux_sym_4202.aux_sym_60 (a : aux_sym_4202 j f) (b : aux_sym_4202 k g) : aux_sym_4202 (max j k) (f - g) := AuxNs1678.aux_sym_60 a b
theorem aux_sym_4202.aux_sym_191 (a : aux_sym_4202 j f) : aux_sym_4202 j (-f) := AuxNs1678.aux_sym_191 a
theorem aux_sym_4202.mul (a : aux_sym_4202 j f) (b : aux_sym_4202 k g) : aux_sym_4202 (j + k) (f * g) := AuxNs1678.mul a b
theorem aux_sym_4202.pow (a : aux_sym_4202 j f) (n : ℕ) : aux_sym_4202 (j * n) (f ^ n) := AuxNs1678.pow a n
macro "cn" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact aux_sym_10149.aux_sym_62 | exact aux_sym_10149.aux_sym_256 | apply aux_sym_10149.add | apply aux_sym_10149.aux_sym_60 | apply aux_sym_10149.aux_sym_191 | apply aux_sym_10149.mul | apply aux_sym_10149.pow | exact aux_sym_10149.aux_sym_121 _))
macro "gg" : tactic => `(tactic| ((with_reducible apply aux_sym_4202.mono); (focus (repeat' with_reducible first | exact aux_sym_4202.aux_decl_458 (by assumption) | assumption | exact aux_sym_4202.aux_decl_268 | exact aux_sym_4202.aux_decl_458 aux_sym_10149.aux_sym_62 | apply aux_sym_4202.add | apply aux_sym_4202.aux_sym_60 | apply aux_sym_4202.aux_sym_191 | apply aux_sym_4202.mul | apply aux_sym_4202.pow | exact aux_sym_4202.aux_decl_458 (aux_sym_10149.aux_sym_121 _))); decide))

theorem aux_sym_22.z (R : aux_sym_22 K t) (a : aux_sym_6 g < 1) (x : R.V) : R.ρ x g = 0 := (R.ker g).1 a x
theorem aux_sym_22.nz (R : aux_sym_22 K t) (h : aux_sym_10149 c) (a : aux_sym_6 c = 1) (x : R.V) : R.ρ x c ≠ 0 := fun z => (R.fld_625 c h x z).ne a
theorem aux_decl_65 (hr : 0 < r) : ∃ (B : Type) (_ : CommRing B) (φ : A →+* B), ∀ g, φ g = 0 ↔ aux_sym_6 g < r :=
  ⟨A ⧸ aux_sym_733 K t r hr, inferInstance, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem aux_decl_4 (R : aux_sym_22 K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → K) (i : Fin n) : ‖c i‖ ≤ aux_sym_344 K t (∑ i, ι (c i) * f i) := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => ‖c i‖
  refine (hm i).trans (le_of_not_gt fun b => ?_)
  have p : 0 < ‖c m‖ := (aux_le_lem_6822 _).trans_lt b
  have q : ∀ i, ‖c i / c m‖ ≤ 1 := fun i => by rw [norm_div, div_le_one p]; exact hm i
  have e : aux_sym_6 (∑ i, aux_sym_5653 _ (q i) * f i) < 1 := by
    have : ((∑ i, aux_sym_5653 _ (q i) * f i : A) : F) = (∑ i, ι (c i) * f i) / ι (c m) := by
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        show ι (c i / c m) * f i = _
        rw [map_div₀]; ring
    rw [aux_sym_6, this, aux_eq_lem_6719, div_lt_one p]; exact b
  have := R.z e x
  rw [map_sum] at this
  refine R.nz (of_norm_lem_8 _ (q m)) ?_ x (h _ (fun i => aux_sym_22.aux_sym_135 (of_norm_lem_8 _ (q i)) x) (by simpa only [map_mul] using this) m)
  rw [norm_eq_lem_38, div_self (norm_pos_iff.1 p), norm_one]
theorem sum_le_lem_428 (R : aux_sym_22 K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → A) (hc : ∀ i, aux_sym_10149 (c i)) (i : Fin n) : aux_sym_6 (c i) ≤ aux_sym_6 (∑ i, c i * f i) := by
  choose k hk using hc
  have := aux_decl_4 R f x h k i
  rw [aux_sym_6, aux_sym_6, hk, aux_eq_lem_7830, AddSubmonoidClass.coe_finset_sum]
  simpa only [MulMemClass.coe_mul, hk] using this
theorem opt [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) (hS : Spec K t) (R : aux_sym_22 K t) {n : ℕ} (f : Fin n → A)
    (hf : ∀ i, aux_sym_4202 k (f i)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0) (hg : aux_sym_4202 k g) :
    ∃ c : Fin n → A, (∀ i, aux_sym_10149 (c i) ∧ aux_sym_6 (c i) ≤ aux_sym_6 g) ∧ ∀ (π s : A) (c' : Fin n → A), aux_sym_10149 π → π ≠ 0 →
      g - ∑ i, c i * f i = π * s → (∀ i, aux_sym_10149 (c' i)) → aux_sym_6 (s - ∑ i, c' i * f i) < 1 → aux_sym_6 s < 1 := by
  obtain ⟨c, hc⟩ := hS.opt k n (fun i => f i) g hg (fun i => ⟨hf i, aux_lem_12193 (f i).2⟩)
    fun c a i => (aux_decl_4 R f x h c i).trans_lt (a.aux_sym_344 h2 one_pos)
  have b : ∀ i, ‖c i‖ ≤ aux_sym_6 g := fun i => le_of_not_gt fun a => by
    have p : 0 < ‖c i‖ := (aux_sym_3290 g).trans_lt a
    have := hc (c i) (fun j => -c j / c i) (aux_lem_13007 (by
      have : ((g : F) - ∑ j, ι (c j) * f j) / ι (c i) - ∑ j, ι (-c j / c i) * f j = g / ι (c i) := by
        simp only [map_div₀, map_neg, sub_div, Finset.sum_div, neg_div, neg_mul, Finset.sum_neg_distrib,
          div_mul_eq_mul_div]
        ring
      rw [this, aux_eq_lem_6719, div_lt_one p]; exact a)) i
    rw [norm_div, norm_neg, div_self p.ne'] at this; exact this.false
  refine ⟨fun i => aux_sym_5653 (c i) ((b i).trans (aux_lem_8509 g)), fun i => ⟨of_norm_lem_8 _ _, (norm_eq_lem_38 _ _).le.trans (b i)⟩, ?_⟩
  rintro π s c' ⟨p, hp⟩ h0 e hc' a
  choose k hk using hc'
  have p0 : ι p ≠ 0 := hp ▸ fun z => h0 (Subtype.ext z)
  have e' : (g : F) - ∑ j, ι (c j) * f j = ι p * s := by
    have := congrArg Subtype.val e
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, hp] at this
    exact this
  have := hc p k (aux_lem_13007 (by
    rw [e', mul_div_cancel_left₀ _ p0]
    rw [aux_sym_6, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum] at a
    simpa only [MulMemClass.coe_mul, hk] using a))
  have z : aux_sym_6 (∑ i, c' i * f i) < 1 := (R.ker _).2 fun x => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, R.z (g := c' i) (by rw [aux_sym_6, hk, aux_eq_lem_7830]; exact this i), zero_mul]
  simpa using aux_lt_lem_234 a z

end aux_sym_5167.AuxNs1900
