import Proofs.Derivation.DerivationPolyIdealDefs
import Proofs.Valuation.ValuationDerivationLocalRingIff

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F] (t : F) [aux_sym_10736 K t]
local notation "ι" => algebraMap K F

def aux_decl_268 : aux_sym_3833 K t := ⟨t, aux_le_lem_8088⟩
variable {K t} in
def aux_sym_10149 (g : aux_sym_3833 K t) : Prop := ∃ c : K, (g : F) = ι c

structure aux_sym_22 where
  V : Type
  root : V
  κ : V → Type
  aux_sym_4696 : ∀ x, Field (κ x)
  G : ∀ x, AuxStruct114 (κ x)
  ρ : ∀ x, aux_sym_3833 K t →+* κ x
  ker : ∀ g : aux_sym_3833 K t, aux_sym_344 K t g < 1 ↔ ∀ x, ρ x g = 0
  fld_625 : ∀ g : aux_sym_3833 K t, aux_sym_10149 g → ∀ x, ρ x g = 0 → aux_sym_344 K t g < 1
  aux_sym_8507 : ∀ x z, z ∈ (G x).C ↔ ∃ g, aux_sym_10149 g ∧ z = ρ x g
  aux_sym_2812 : ∀ x, ρ x (aux_decl_268 K t) ∉ (G x).C
  Adj : aux_sym_3833 K t → (Σ x, (G x).D) → (Σ x, (G x).D) → Prop
  adj : ∀ m e e', Adj m e e' → ∀ f ∈ [e, e'], (G f.1).v f.2 (ρ f.1 m) = max 1 ((G f.1).v f.2 (ρ f.1 (aux_decl_268 K t)))
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ m d d', Adj m ⟨y, d⟩ ⟨z, d'⟩) root x
attribute [instance] aux_sym_22.aux_sym_4696

variable {K t}
theorem aux_sym_10149.add {f g : aux_sym_3833 K t} (a : aux_sym_10149 f) (b : aux_sym_10149 g) : aux_sym_10149 (f + g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c + d, by simp [a, b]⟩
theorem aux_sym_10149.aux_sym_60 {f g : aux_sym_3833 K t} (a : aux_sym_10149 f) (b : aux_sym_10149 g) : aux_sym_10149 (f - g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c - d, by simp [a, b]⟩
theorem aux_sym_10149.mul {f g : aux_sym_3833 K t} (a : aux_sym_10149 f) (b : aux_sym_10149 g) : aux_sym_10149 (f * g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c * d, by simp [a, b]⟩
theorem aux_sym_10149.pow {f : aux_sym_3833 K t} (a : aux_sym_10149 f) (n : ℕ) : aux_sym_10149 (f ^ n) := by
  obtain ⟨c, a⟩ := a; exact ⟨c ^ n, by simp [a]⟩
theorem aux_sym_10149.aux_sym_62 : aux_sym_10149 (1 : aux_sym_3833 K t) := ⟨1, by simp⟩

namespace aux_sym_22
variable (R : aux_sym_22 K t)
abbrev T (x : R.V) : R.κ x := R.ρ x (aux_decl_268 K t)
def aux_sym_8606 (k : ℕ) (y : ∀ x, R.κ x) : Prop := (∀ x, (R.G x).H (R.T x) k (y x)) ∧
  ∀ m e e', R.Adj m e e' → ∃ g, aux_sym_10149 g ∧ ∀ f ∈ [e, e'], (R.G f.1).v f.2 (y f.1 / R.ρ f.1 m ^ k - R.ρ f.1 g) < 1
variable {R} {j k : ℕ} {y z : ∀ x, R.κ x}
theorem aux_sym_135 {g : aux_sym_3833 K t} (a : aux_sym_10149 g) (x : R.V) : R.ρ x g ∈ (R.G x).C := (R.aux_sym_8507 x _).2 ⟨g, a, rfl⟩
theorem aux_sym_10485 {g : aux_sym_3833 K t} (a : aux_sym_10149 g) {x : R.V} (h : R.ρ x g = 0) (x' : R.V) : R.ρ x' g = 0 :=
  (R.ker g).1 (R.fld_625 g a x h) x'
theorem aux_sym_8606.aux_decl_458 {g : aux_sym_3833 K t} (a : aux_sym_10149 g) : R.aux_sym_8606 0 fun x => R.ρ x g :=
  ⟨fun x => AuxStruct114.H.aux_sym_135 (aux_sym_135 a x), fun _ _ _ _ => ⟨g, a, fun _ _ => by simp⟩⟩
theorem aux_sym_8606.congr (a : R.aux_sym_8606 k y) (h : ∀ x, z x = y x) : R.aux_sym_8606 k z := by rwa [funext h]
theorem aux_sym_8606.add (a : R.aux_sym_8606 k y) (b : R.aux_sym_8606 k z) : R.aux_sym_8606 k fun x => y x + z x := by
  refine ⟨fun x => by simpa using (a.1 x).add (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.add hg', fun f hf => ?_⟩
  convert Valuation.map_add_lt _ (a f hf) (b f hf) using 2
  rw [map_add]; ring
theorem aux_sym_8606.mul (a : R.aux_sym_8606 j y) (b : R.aux_sym_8606 k z) : R.aux_sym_8606 (j + k) fun x => y x * z x := by
  refine ⟨fun x => (a.1 x).mul (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.mul hg', fun f hf => ?_⟩
  have c1 := (R.G f.1).const f.2 _ (aux_sym_135 hg f.1)
  have c2 := Valuation.map_add_le _ (b f hf).le ((R.G f.1).const f.2 _ (aux_sym_135 hg' f.1))
  have aux_sym_10146 := mul_lt_one_of_lt_of_le (a f hf) c2
  have aux_sym_10046 := mul_lt_one_of_lt_of_le (b f hf) c1
  rw [← map_mul] at aux_sym_10146 aux_sym_10046
  convert Valuation.map_add_lt _ aux_sym_10146 aux_sym_10046 using 2
  rw [map_mul, pow_add, ← div_mul_div_comm]; ring
theorem aux_sym_8606.pow (a : R.aux_sym_8606 j y) (n : ℕ) : R.aux_sym_8606 (j * n) fun x => y x ^ n := by
  induction n with
  | zero => exact (aux_sym_8606.aux_decl_458 aux_sym_10149.aux_sym_62).congr fun x => by simp
  | succ n ih => exact (ih.mul a).congr fun x => pow_succ _ _
theorem aux_sym_8606.up (o : R.aux_sym_8606 1 fun _ => 1) (a : R.aux_sym_8606 j y) (h : j ≤ k) : R.aux_sym_8606 k y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have := a.mul (o.pow n)
  rw [one_mul] at this
  exact this.congr fun x => by simp
theorem aux_sym_8606.add' (o : R.aux_sym_8606 1 fun _ => 1) (a : R.aux_sym_8606 j y) (b : R.aux_sym_8606 k z) :
    R.aux_sym_8606 (max j k) fun x => y x + z x := (aux_sym_8606.up o a (le_max_left _ _)).add (aux_sym_8606.up o b (le_max_right _ _))
theorem aux_sym_65 {x : R.V} {c : R.κ x} (hc : c ∈ (R.G x).C) {d : (R.G x).D} (h : (R.G x).v d c < 1) : c = 0 := by
  by_contra h0; exact h.ne (AuxStruct114.aux_sym_303 hc h0 d)
theorem aux_decl_111 {κ : Type} [Field κ] (G : AuxStruct114 κ) (n : ℕ) : ∀ a b : κ, a ^ 2 ^ n = b ^ 2 ^ n → a = b := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih => intro a b h; rw [pow_succ, pow_mul, pow_mul] at h; exact ih a b (G.aux_sym_58 h)
theorem aux_sym_229 {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
    (h : ∀ x d, ∃ k n y, R.aux_sym_8606 k y ∧ R.aux_sym_8606 k (fun x => c x ^ 2 ^ n * y x) ∧
      (R.G x).v d (y x) = max 1 ((R.G x).v d (R.T x)) ^ k) : ∃ g, aux_sym_10149 g ∧ ∀ x, c x = R.ρ x g := by
  obtain ⟨a, ha, e0⟩ := (R.aux_sym_8507 _ _).1 (hc R.root)
  refine ⟨a, ha, fun x => ?_⟩
  induction R.conn x with
  | refl => exact e0
  | @tail x x' _ s ih =>
    obtain ⟨m, d, d', s⟩ := s
    obtain ⟨k, n, y, h1, h2, h3⟩ := h x d
    obtain ⟨g, hg, a1⟩ := h1.2 m _ _ s
    obtain ⟨g', hg', a2⟩ := h2.2 m _ _ s
    have key : ∀ f ∈ [(⟨x, d⟩ : Σ x, (R.G x).D), ⟨x', d'⟩], c f.1 ^ 2 ^ n * R.ρ f.1 g - R.ρ f.1 g' = 0 := fun f hf => by
      have b := (R.G f.1).C.pow_mem (hc f.1) (2 ^ n)
      refine aux_sym_65 (sub_mem (mul_mem b (aux_sym_135 hg _)) (aux_sym_135 hg' _)) (d := f.2) ?_
      have aux_sym_10146 := mul_lt_one_of_lt_of_le (a1 f hf) ((R.G f.1).const f.2 _ b)
      rw [← map_mul] at aux_sym_10146
      convert Valuation.map_sub_lt _ (a2 f hf) aux_sym_10146 using 2
      ring
    have n0 : R.ρ x' g ≠ 0 := fun z => by
      have b := a1 ⟨x, d⟩ (by simp)
      have b' := R.adj m _ _ s ⟨x, d⟩ (by simp)
      simp only at b b'
      rw [aux_sym_10485 hg z x, sub_zero, map_div₀, map_pow, b', h3,
        div_self (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')] at b
      exact b.false
    have aux_sym_5336 := key ⟨x, d⟩ (by simp)
    have aux_sym_5555 := key ⟨x', d'⟩ (by simp)
    simp only at aux_sym_5336 aux_sym_5555
    have aux_sym_3657 := aux_sym_10485 (((ha.pow (2 ^ n)).mul hg).aux_sym_60 hg') (x := x) (by rw [map_sub, map_mul, map_pow, ← ih, aux_sym_5336]) x'
    rw [map_sub, map_mul, map_pow] at aux_sym_3657
    exact aux_decl_111 (R.G x') n _ _ (mul_right_cancel₀ n0 (by linear_combination aux_sym_5555 - aux_sym_3657))
variable (o : R.aux_sym_8606 1 fun _ => 1) (aux_sym_2141 : R.aux_sym_8606 1 R.T) {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
include o aux_sym_2141 hc
theorem aux_eq_lem_4399 (m n : ℕ) (a : R.aux_sym_8606 j fun x => c x ^ 2 ^ m) (b : R.aux_sym_8606 k fun x => c x ^ 2 ^ n * R.T x ^ k) :
    ∃ g, aux_sym_10149 g ∧ ∀ x, c x = R.ρ x g := aux_sym_229 hc fun x d => by
  rcases le_total ((R.G x).v d (R.T x)) 1 with h | h
  · exact ⟨j, m, fun _ => 1, by simpa using o.pow j, a.congr fun x => mul_one _, by simp [max_eq_left h]⟩
  · exact ⟨k, n, _, by simpa using aux_sym_2141.pow k, b, by simp [max_eq_right h]⟩
theorem aux_eq_lem_1409 (m n : ℕ) (hy : R.aux_sym_8606 j y) (h1 : ∀ x d, (R.G x).v d (1 + R.T x) < 1 → (R.G x).v d (y x) = 1)
    (a : R.aux_sym_8606 j fun x => c x ^ 2 ^ m * y x) (b : R.aux_sym_8606 k fun x => c x ^ 2 ^ n * (1 + R.T x) ^ k) :
    ∃ g, aux_sym_10149 g ∧ ∀ x, c x = R.ρ x g := aux_sym_229 hc fun x d => by
  rcases lt_or_ge ((R.G x).v d (1 + R.T x)) 1 with h | h
  · have : (R.G x).v d (R.T x) ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one ((R.G x).v d)).le
    exact ⟨j, m, y, hy, a, by simp [max_eq_left this, h1 x d h]⟩
  · refine ⟨k, n, _, by simpa using (o.add aux_sym_2141).pow k, b, ?_⟩
    rw [map_pow]; congr 1
    refine le_antisymm (by simpa using ((R.G x).v d).map_add 1 (R.T x)) (max_le h ?_)
    simpa using Valuation.map_sub_le _ le_rfl ((map_one ((R.G x).v d)).le.trans h)
end aux_sym_22

macro "w113447" o:term : tactic => `(tactic| ((apply aux_sym_22.aux_sym_8606.up $o); (focus (repeat' with_reducible first | assumption | exact aux_sym_22.aux_sym_8606.aux_decl_458 (by assumption) | apply aux_sym_22.aux_sym_8606.add' $o | apply aux_sym_22.aux_sym_8606.mul | apply aux_sym_22.aux_sym_8606.pow)); decide))

variable {D : Derivation K F F} (Φ : Frame D t)
theorem Frame.le (x : Φ.V) (g : aux_sym_3833 K t) : (Φ.S x).aux_sym_6643 g ≤ 1 := aux_iff_lem_1973.1 g.2 _ (Φ.aux_sym_3533 x)
omit [aux_sym_10736 K t] in
theorem Frame.aux_sym_3399 (x : Φ.V) (c : K) : 1 ≤ (Φ.S x).aux_sym_6643 (t - ι c) := by
  have := (Φ.aux_sym_3533 x).2 (Polynomial.X - Polynomial.C c)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  rw [this]
  refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
  simp
theorem Frame.aux_decl_162 (x : Φ.V) : (Φ.S x).aux_sym_6643 t = 1 := le_antisymm (Φ.le x (aux_decl_268 K t)) (by simpa using Φ.aux_sym_3399 x 0)
theorem Frame.aux_sym_341 (x : Φ.V) {m : F} (h : m ∈ ({1, t} : Set F)) : (Φ.S x).aux_sym_6643 m = 1 := by
  rcases h with rfl | h
  · simp
  · rw [h]; exact Φ.aux_decl_162 x
def Frame.aux_sym_27 (o : Φ.aux_sym_8606 1 fun _ => 1) : aux_sym_22 K t where
  V := Φ.V
  root := Φ.root
  κ x := AuxNs3910 (Φ.S x)
  aux_sym_4696 _ := inferInstance
  G x := toAuxStruct114 (Φ.fld_2792 x)
  ρ x := { toFun g := aux_sym_4713 (Φ.S x) g
           map_one' := aux_eq_lem_8509
           map_mul' a b := aux_eq_lem_8291 (Φ.le x a) (Φ.le x b)
           map_zero' := aux_eq_zero_lem_1636 (by simp)
           map_add' a b := aux_eq_lem_9732 (Φ.le x a) (Φ.le x b) }
  ker g := ⟨fun h x => aux_eq_zero_lem_1636 (aux_iff_lem_1286.1 h _ (Φ.aux_sym_3533 x)), fun h => aux_iff_lem_1286.2 fun w hw => by
    obtain ⟨x, hx⟩ := Φ.aux_sym_1139 w hw
    exact hx.lt_one_iff_lt_one.1 ((aux_lem_12473 (Φ.le x g)).1 (h x))⟩
  fld_625 := by
    rintro g ⟨c, hc⟩ x h
    have := (aux_lem_12473 (Φ.le x g)).1 h
    rw [hc] at this ⊢
    rw [aux_eq_lem_7830]
    exact lt_of_not_ge fun b => this.not_ge (by simpa using ((Φ.aux_sym_3533 x).1 1 c).2 (by simpa using b))
  aux_sym_8507 x z := ⟨fun ⟨c, h, e⟩ => ⟨⟨ι c, (aux_eq_lem_7830 c).le.trans (by simpa using ((Φ.aux_sym_3533 x).1 c 1).1 (by simpa using h))⟩,
    ⟨c, rfl⟩, e.symm⟩, fun ⟨g, ⟨c, hc⟩, e⟩ => ⟨c, hc ▸ Φ.le x g, by rw [e, ← hc]; rfl⟩⟩
  aux_sym_2812 x := fun ⟨c, h, e⟩ => (Φ.aux_sym_3399 x c).not_gt ((aux_iff_lem_1374 (Φ.aux_decl_162 x).le h).1 e.symm)
  Adj m e e' := Φ.Adj e e' ∧ (m : F) ∈ ({1, t} : Set F) ∧ (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t)
  adj m e e' h f hf := by
    show aux_sym_4028 f.2 (aux_sym_4713 _ m) = max 1 (aux_sym_4028 f.2 (aux_sym_4713 _ t))
    refine (aux_eq_lem_9742 (S := Φ.S f.1) f.2 (Φ.aux_sym_341 f.1 h.2.1)).trans
      (Eq.trans ?_ (congrArg (max 1) (aux_eq_lem_9742 (S := Φ.S f.1) f.2 (Φ.aux_decl_162 f.1)).symm))
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h.2.2
    · exact (o.2 _ _ h.1 _ h.2.1 h.2.2).1
  conn x := by
    induction Φ.conn x with
    | refl => exact .refl
    | @tail y z _ s ih =>
      obtain ⟨d, d', h⟩ := s
      refine ih.tail ?_
      rcases le_total ((Φ.S y).w d t) 1 with a | a
      · exact ⟨1, d, d', h, Or.inl rfl, (map_one ((Φ.S y).w d)).trans (max_eq_left a).symm⟩
      · exact ⟨aux_decl_268 K t, d, d', h, Or.inr rfl, (max_eq_right a).symm⟩
variable {Φ}
theorem Frame.aux_sym_8606.le {k : ℕ} {Y : Φ.V → F} (a : Φ.aux_sym_8606 k Y) (x : Φ.V) : (Φ.S x).aux_sym_6643 (Y x) ≤ 1 := by
  by_cases h : Nonempty (Φ.S x).Dir
  · obtain ⟨d⟩ := h
    rcases le_total ((Φ.S x).w d t) 1 with b | b
    · simpa using aux_le_lem_10689 (Φ.S x) (h := 1) d (by simpa [max_eq_left b] using a.1 x d)
    · simpa [Φ.aux_decl_162] using aux_le_lem_10689 (Φ.S x) (h := t ^ k) d (by simpa [max_eq_right b] using a.1 x d)
  · obtain ⟨c, hc⟩ := (Φ.S x).regular t fun d => (h ⟨d⟩).elim
    exact ((Φ.aux_sym_3399 x c).not_gt hc).elim
theorem Frame.aux_sym_8606.aux_sym_27 (o : Φ.aux_sym_8606 1 fun _ => 1) {k : ℕ} {Y : Φ.V → F} (a : Φ.aux_sym_8606 k Y) :
    (Φ.aux_sym_27 o).aux_sym_8606 k fun x => aux_sym_4713 (Φ.S x) (Y x) := by
  refine ⟨fun x d => ?_, fun m e e' h => ?_⟩
  · exact ((aux_le_lem_7040 (S := Φ.S x) d (a.le x)).trans (a.1 x d)).trans_eq
      (congrArg (fun z => max 1 z ^ k) (aux_eq_lem_9742 (S := Φ.S x) d (Φ.aux_decl_162 x)).symm)
  · obtain ⟨-, c, h1, h2⟩ := a.2 _ _ h.1 _ h.2.1 h.2.2
    have q : ∀ x, (Φ.S x).aux_sym_6643 (Y x / (m : F) ^ k) ≤ 1 := fun x => by
      rw [map_div₀, map_pow, Φ.aux_sym_341 x h.2.1, one_pow, div_one]; exact a.le x
    have hc : (Φ.S e.1).aux_sym_6643 (ι c) ≤ 1 := by
      have b := (aux_le_lem_10689 (Φ.S e.1) (h := 1) e.2 (h1.le.trans (map_one _).ge)).trans (map_one _).le
      exact (congrArg (Φ.S e.1).aux_sym_6643 (sub_sub_cancel _ _).symm).trans_le (Valuation.map_sub_le _ (q e.1) b)
    let g : aux_sym_3833 K t := ⟨ι c, (aux_eq_lem_7830 c).le.trans (by simpa using ((Φ.aux_sym_3533 e.1).1 c 1).1 (by simpa using hc))⟩
    refine ⟨g, ⟨c, rfl⟩, fun f hf => ?_⟩
    have m0 : (m : F) ^ k ≠ 0 := pow_ne_zero _ fun z => by simpa [z] using Φ.aux_sym_341 f.1 h.2.1
    have m1 : (Φ.aux_sym_27 o).ρ f.1 m ≠ 0 := fun z => ((aux_lem_12473 (Φ.le f.1 m)).1 z).ne (Φ.aux_sym_341 f.1 h.2.1)
    have e0 : aux_sym_4713 (Φ.S f.1) ((m : F) ^ k) = aux_sym_4713 (Φ.S f.1) m ^ k := map_pow ((Φ.aux_sym_27 o).ρ f.1) m k
    have e1 : aux_sym_4713 (Φ.S f.1) (Y f.1) / aux_sym_4713 (Φ.S f.1) m ^ k - aux_sym_4713 (Φ.S f.1) (ι c) =
        aux_sym_4713 (Φ.S f.1) (Y f.1 / (m : F) ^ k - ι c) := by
      have aux_sym_1112 : aux_sym_4713 (Φ.S f.1) m ≠ 0 := m1
      have hc' : (Φ.S f.1).aux_sym_6643 (ι c) ≤ 1 := Φ.le f.1 g
      have hm : (Φ.S f.1).aux_sym_6643 ((m : F) ^ k) ≤ 1 := Φ.le f.1 (m ^ k)
      rw [aux_eq_lem_5745 (q f.1) hc', sub_left_inj, div_eq_iff (pow_ne_zero _ aux_sym_1112), ← e0, ← aux_eq_lem_8291 (q f.1) hm,
        div_mul_cancel₀ _ m0]
    refine (congrArg (aux_sym_4028 (S := Φ.S f.1) f.2) e1).trans_lt ?_
    refine (aux_le_lem_7040 (S := Φ.S f.1) f.2 (Valuation.map_sub_le _ (q f.1) (Φ.le f.1 g))).trans_lt ?_
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h1
    · exact h2

end aux_sym_5167.AuxNs1900
