import Proofs.Derivation.DerivationAlgHomEq
import Proofs.Derivation.DerivationEq4
import Proofs.Valuation.ValuationDerivationAlgHom10
import Proofs.Valuation.ValuationDerivationRingHomEq
import Proofs.Valuation.ValuationDerivationPolyMem3

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

def AuxNs6628.derivationAlgHomNormDef : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (X L : Γ) (aux_sym_5270 : K),
  aux_sym_4461.aux_sym_9970 D b → norm_aux K S.aux_sym_6643 → Nonempty S.Dir → aux_sym_4461.Flat S b X → aux_sym_4461.auxDef_11277 S b L →
  S.aux_sym_6643 (algebraMap K F aux_sym_5270) = L → ∃ c : K, ‖c‖ = 1 ∧ valuationDerivationAlgHomDef_3 D b aux_sym_5270 c S.aux_sym_6643 ∧ ∀ d, valuationDerivationAlgHomDef_3 D b aux_sym_5270 c (S.w d)

theorem of_list_lem_24 {F : Type} [Field F] (N : ℕ) (L : List F) : (auxDef_1897 N L).Finite := by
  refine ((Set.Finite.pi' fun _ : Fin L.length => Set.finite_Icc (-(N : ℤ)) N).image
    fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F} {T T' : (F → F) → Set F}
theorem aux_lem_26541 (a : Fin 4 → F) : (aux_sym_4461.aux_sym_363 D a).Finite := by
  refine (Set.finite_iUnion fun q : Fin 4 × Fin 4 => Set.toFinite
    ({a q.1, a q.1 ^ 8 + a q.2 ^ 8, a q.1 ^ 8 - a q.2 ^ 8, aux_sym_68 D a q.1 q.2} : Set F)).subset ?_
  rintro g ⟨i, j, h⟩
  exact Set.mem_iUnion.2 ⟨(i, j), h⟩
def complexDef_447 (C : Complex 2 K F D B T) (h : ∀ δ, T' δ ⊆ T δ) : Complex 2 K F D B T' where
  V := C.V
  finite := C.finite
  root := C.root
  S := C.S
  Edge := C.Edge
  symm := C.symm
  kinds x d := (C.kinds x d).imp id (Or.imp id fun ⟨n, hn, u, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ =>
    ⟨n, hn, u, a1, a2, a3, aux_sym_6438, fun g hg => aux_sym_6135 g (h _ hg)⟩)
  edge e e' he := ⟨(C.edge e e' he).1, (C.edge e e' he).2.imp fun _ b => ⟨b.1, fun g hg => b.2 g (h _ hg)⟩⟩
  conn := C.conn
def complexDef_62 {C : Complex 2 K F D B T} (c : Core C) (h : ∀ δ, T' δ ⊆ T δ) : Core (complexDef_447 C h) where
  core := c.core
  up := c.up
  aux_sym_7863 := c.aux_sym_7863
  height := c.height
  side := c.side
  full := c.full
  marks u hu hg := by
    obtain ⟨x, d, m⟩ := c.marks u hu hg
    exact ⟨x, d, fun g hg => m.1 g (h _ hg), m.2⟩
theorem aux_eq_lem_10160 (C : Complex 2 K F D B T) (k : K) (h : ∀ δ, algebraMap K F k ∈ T δ) (x : C.V) :
    (C.S x).aux_sym_6643 (algebraMap K F k) = (C.S C.root).aux_sym_6643 (algebraMap K F k) := by
  induction C.conn x with
  | refl => rfl
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    obtain ⟨len, -, b⟩ := (C.edge _ _ s).2
    have aux_sym_8407 : aux_sym_6360 ((C.S z).w d' (algebraMap K F k)) = aux_sym_6360 ((C.S y).w d (algebraMap K F k)) -
      len * aux_sym_9748 ((C.S y).w d (algebraMap K F k)) := (b _ (h _)).2.1
    rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S y).size, (C.S z).size] at aux_sym_8407
    rw [← ih]
    rcases eq_or_ne (algebraMap K F k) 0 with e | e
    · simp [e]
    · have c1 := (C.S z).aux_sym_6643.ne_zero_iff.2 e
      have aux_sym_10146 := (C.S y).aux_sym_6643.ne_zero_iff.2 e
      exact le_antisymm ((aux_sym_2097 c1 aux_sym_10146).2 (Or.inr ⟨aux_sym_8407, by rw [(C.S y).aux_sym_4058, (C.S z).aux_sym_4058]⟩))
        ((aux_sym_2097 aux_sym_10146 c1).2 (Or.inr ⟨aux_sym_8407.symm, by rw [(C.S y).aux_sym_4058, (C.S z).aux_sym_4058]⟩))
def aux_sym_1601 (D : Derivation K F F) (b : Fin 4 → F) (k : K) (w : Valuation F Γ) : Prop :=
  (∀ i j, w (aux_sym_68 D b i j) ≤ w (algebraMap K F k * b 3 ^ 2)) ∧ ∃ i j, w (algebraMap K F k * b 3 ^ 2) ≤ w (aux_sym_68 D b i j)
variable {b : Fin 4 → F} {k : K} {w w' : Valuation F Γ}
theorem aux_sym_1601.aux_decl_377 (h : aux_sym_1601 D b k w) (e : w'.IsEquiv w) : aux_sym_1601 D b k w' :=
  ⟨fun i j => (e _ _).2 (h.1 i j), h.2.imp fun _ z => z.imp fun _ z => (e _ _).2 z⟩
theorem aux_sym_1601.aux_sym_2 (h : aux_sym_1601 D b k w) (h0 : b 3 ≠ 0) (h3 : w (b 3) = aux_sym_4 w b) : aux_sym_2 D w b = w (algebraMap K F k) := by
  obtain ⟨h1, i, j, h2⟩ := h
  rw [AuxNs3564.aux_sym_2, ← h3, div_eq_iff (pow_ne_zero 2 (w.ne_zero_iff.2 h0)), ← map_pow, ← map_mul]
  exact le_antisymm (Finset.sup_le fun q _ => h1 q.1 q.2) (h2.trans
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (i, j))))
theorem aux_sym_1601.aux_sym_82 (h : aux_sym_1601 D b k w) (s : aux_sym_4461.aux_sym_9970 D b) : k ≠ 0 := by
  rintro rfl
  exact s.aux_sym_8187 0 1 (by decide) (by simpa using h.1 0 1)
theorem aux_exists_lem_202 (S : aux_sym_348 2 K F D) (h0 : b 3 ≠ 0) : ∃ k, aux_sym_1601 D b k S.aux_sym_6643 := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D b q.1 q.2)
  obtain ⟨k, hk⟩ := S.scale (aux_sym_68 D b i j / b 3 ^ 2)
  rw [map_div₀, div_eq_iff (S.aux_sym_6643.ne_zero_iff.2 (pow_ne_zero 2 h0)), ← map_mul] at hk
  exact ⟨k, fun i' j' => (h (i', j')).trans hk.le, i, j, hk.ge⟩
theorem aux_lem_31275 (h0 : b 3 ≠ 0) (h3 : w (b 3) = aux_sym_4 w b) (i j : Fin 4) : w (aux_sym_68 D b i j / b 3 ^ 2) ≤ aux_sym_2 D w b := by
  rw [map_div₀, map_pow, h3, AuxNs3564.aux_sym_2, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (i, j))) le_rfl
end

variable {K F : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  {D : Derivation K F F}
theorem eq_of_valuation_lem_73 (p1 : AuxNs6628.aux_sym_918) (p2 : AuxNs6628.aux_sym_3199) (S : aux_sym_348 2 K F D) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h_step_38197 : ζ ^ 8 = -1) (hs : aux_sym_4461.aux_sym_9970 D a) (hd : Nonempty S.Dir) (hO : ∀ d, aux_sym_4461.AuxStruct21 D (S.w d) (S.δ d) a ζ X)
    {w : Valuation F Γ} (hw : w ∈ AuxNs417 K (a 1 / a 3)) (he : S.aux_sym_6643.IsEquiv w) :
    S.aux_sym_6643 (a 3) = aux_sym_4 S.aux_sym_6643 a ∧ aux_sym_2 D S.aux_sym_6643 a ^ 2 = X := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have up : ∀ d i, S.w d (a i) = aux_sym_4 (S.w d) a → S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a := fun d i h => by
    obtain ⟨k, hk⟩ := aux_eq_lem_4931 S.aux_sym_6643 a
    exact le_antisymm (aux_sym_4695 _ _ _) (hk ▸ aux_le_lem_10689 S d (h ▸ aux_sym_4695 _ _ _))
  have aux_sym_395 : ∀ m, S.aux_sym_6643 (a m) ≠ aux_sym_4 S.aux_sym_6643 a → ∀ d i, i ≠ m → S.w d (a i) = aux_sym_4 (S.w d) a := fun m h d i hi => by
    have := eq_of_valuation_lem_257 h_step_38197 (p1 K F D _ _ a _ X (aux_lt_lem_684 S d aux_sym_7395) h_step_38197 hs (hO d)).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (up d m (b.symm.trans this))).elim
  have t1 : S.aux_sym_6643 (a 1) = S.aux_sym_6643 (a 3) := by
    have := he.eq_one_iff_eq_one.2 (eq_of_valuation_lem_109 hw)
    rwa [map_div₀, div_eq_one_iff_eq (S.aux_sym_6643.ne_zero_iff.2 (hs.ne 3))] at this
  have h3 : S.aux_sym_6643 (a 3) = aux_sym_4 S.aux_sym_6643 a := by_contra fun h => h (t1.symm.trans (up hd.some 1 (aux_sym_395 3 h _ 1 (by decide))))
  have all : ∀ m, S.aux_sym_6643 (a m) = aux_sym_4 S.aux_sym_6643 a := fun m => by_contra fun h => by
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀, aux_sym_395 m h d 1 (fun z => h (z ▸ t1.trans h3)), ← aux_sym_395 m h d 3 (fun z => h (z ▸ h3)),
        div_self ((S.w d).ne_zero_iff.2 (hs.ne 3))]
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 hc).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨e, aux_sym_7719⟩ := aux_lem_4787 K F D S ((aux_lem_26541 (D := D) a).toFinset.erase 0) (Finset.notMem_erase _ _) hd
  have cmp : ∀ g ∈ aux_sym_4461.aux_sym_363 D a, S.w e g = S.aux_sym_6643 g := fun g hg => by
    rcases eq_or_ne g 0 with rfl | aux_sym_6713
    · simp
    · exact eq_of_derivation_lem_185 S e (aux_sym_7719 g (Finset.mem_erase.2 ⟨aux_sym_6713, (Set.Finite.mem_toFinset _).2 hg⟩))
  have c1 : ∀ i, S.w e (a i) = S.aux_sym_6643 (a i) := fun i => cmp _ ⟨i, i, Or.inl rfl⟩
  have aux_sym_10146 : aux_sym_4 (S.w e) a = aux_sym_4 S.aux_sym_6643 a := by simp only [aux_sym_4, c1]
  have aux_sym_10046 : ∀ i j, S.w e (aux_sym_68 D a i j) = S.aux_sym_6643 (aux_sym_68 D a i j) := fun i j => cmp _ ⟨i, j, Or.inr (Or.inr (Or.inr rfl))⟩
  have b := (p2 K F D _ _ a _ X (aux_lt_lem_684 S e aux_sym_7395) h_step_38197 hs (hO e) fun i => by rw [c1, aux_sym_10146, all]).2.1
  simp only [aux_sym_2, aux_sym_10146, aux_sym_10046] at b ⊢
  exact ⟨h3, b⟩
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem of_alg_hom_lem_138 {V : Type} [Finite V] (S : V → aux_sym_348 2 K F D) {b : Fin 4 → F} {l : K} (W : aux_sym_4461.AuxNs1902) (hf : aux_decl_37 D)
    (hc : AuxNs699 K F) (s : aux_sym_4461.aux_sym_9970 D b) (aux_sym_7933 : l ≠ 0) (hN : ∀ x, norm_aux K (S x).aux_sym_6643)
    (aux_sym_5928 : ∀ w ∈ AuxNs417 K (b 1 / b 3), ∃ x, (S x).aux_sym_6643.IsEquiv w)
    (h : ∀ x, (∃ w ∈ AuxNs417 K (b 1 / b 3), (S x).aux_sym_6643.IsEquiv w) → (S x).aux_sym_6643 (b 3) = aux_sym_4 (S x).aux_sym_6643 b ∧
      (∀ i j, (S x).aux_sym_6643 (aux_sym_68 D b i j / b 3 ^ 2) ≤ (S x).aux_sym_6643 (algebraMap K F l)) ∧
      (S x).aux_sym_6643 (aux_sym_68 D b 2 0 / (b 3 ^ 2 * algebraMap K F l) - b 0 / b 3 * (b 2 / b 3)) < 1) :
    AuxStruct10 D (fun j => b j / b 3) l := by
  have le : ∀ g, (∀ x, (∃ w ∈ AuxNs417 K (b 1 / b 3), (S x).aux_sym_6643.IsEquiv w) → (S x).aux_sym_6643 g ≤ 1) → Le K (b 1 / b 3) g 1 :=
    fun g z => by simpa using norm_lem_5 S (c := 1) hN aux_sym_5928 fun x hx => by simpa using z x hx
  refine ⟨hf, hc, aux_lem_13697 s, aux_lem_8216 hf W (aux_lem_13697 s), div_self (s.ne 3), aux_sym_7933,
    fun i j => ⟨le _ fun x hx => ?_, le _ fun x hx => ?_⟩, aux_lem_10626 S hN aux_sym_5928 fun x hx => ?_⟩
  · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S x).aux_sym_6643.ne_zero_iff.2 (s.ne 3))), (h x hx).1]
    exact aux_sym_4695 _ _ _
  · rw [aux_sym_9366, aux_eq_lem_1587 b (s.ne 3), map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((S x).aux_sym_6643.ne_zero_iff.2 ((map_ne_zero _).2 aux_sym_7933)))]
    exact (h x hx).2.1 j i
  · rw [aux_sym_9366, aux_eq_lem_1587 b (s.ne 3), div_div]
    exact (h x hx).2.2

theorem aux_lem_3030 (p1 : AuxNs6628.aux_sym_918) (p2 : AuxNs6628.aux_sym_3199) (sf : AuxNs6628.derivationAlgHomNormDef) (aux_sym_403 : AuxNs6628.derivationAlgHomComplexDef_6) (aux_sym_741 : AuxNs6628.AuxNs339)
    (aux_sym_2110 : AuxNs6628.derivationComplexNormDef) (aux_sym_5086 : AuxNs6628.derivationAlgHomComplexDef) : auxDef_9083 := by
  intro hR h_step_24630 h_step_46992 W hP h_step_5525 K F _ _ _ _ _ _ D a ζ h2 hζ hf hc hW hs
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_step_38197 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Fin 4 → F, b = fun i => aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a := ⟨_, rfl⟩
  have aux_sym_6682 : ∀ i, aux_sym_4461.aux_sym_9970 D (b i) := fun i => hb ▸ aux_lem_11627 h_step_38197 (D.map_algebraMap ζ) hs i
  have aux_sym_3389 : b 0 = a := by rw [hb]; rfl
  have ms := aux_lem_8216 hf W hs
  have hk : ∀ i, ∃ k, ∃ w ∈ AuxNs417 K (b i 1 / b i 3), aux_sym_1601 D (b i) k w := fun i => by
    obtain ⟨C, ⟨c⟩, h1, -⟩ := hW {1, b i 1 / b i 3} (fun _ => {b i 1 / b i 3}) (Set.toFinite _) fun _ => Set.toFinite _
    obtain ⟨x, hx⟩ := aux_sym_7915.exists_of_complex_lem_34 C c (fun x => (h1 x).2) (Or.inl rfl) (Or.inr rfl) (fun _ => rfl) fun z => by
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at z
      exact (aux_sym_6682 i).aux_sym_8187 3 1 (by decide)
        ((mul_eq_zero.1 z).resolve_left (pow_ne_zero 2 (inv_ne_zero ((aux_sym_6682 i).ne 3))))
    obtain ⟨k, hk⟩ := aux_exists_lem_202 (C.S x) ((aux_sym_6682 i).ne 3)
    exact ⟨k, _, hx, hk⟩
  choose k w hw hz using hk
  obtain ⟨E, aux_sym_9634, hE⟩ : ∃ E : Set F, E.Finite ∧ ∀ i j l, derivationAlgHomDef_20 D (b i) (k i) j l ∈ E ∧ b i j / b i l ∈ E ∧
      la D a j l / algebraMap K F (k 0) ∈ E ∧ algebraMap K F (k i) ∈ E :=
    ⟨_, Set.finite_iUnion fun q : Fin 3 × Fin 4 × Fin 4 => Set.toFinite ({derivationAlgHomDef_20 D (b q.1) (k q.1) q.2.1 q.2.2,
      b q.1 q.2.1 / b q.1 q.2.2, la D a q.2.1 q.2.2 / algebraMap K F (k 0), algebraMap K F (k q.1)} : Set F),
      fun i j l => ⟨Set.mem_iUnion.2 ⟨(i, j, l), Or.inl rfl⟩, Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inl rfl)⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inl rfl))⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inr rfl))⟩⟩⟩
  obtain ⟨C, ⟨c⟩, h1, h3, h4⟩ := hW (aux_sym_4461.aux_sym_363 D a ∪ Set.range fun q : Fin 3 × Fin 4 => b q.1 q.2)
    (fun δ => aux_sym_4461.aux_sym_10853 D δ a (algebraMap K F ζ) ∪ E) ((aux_lem_26541 a).union (Set.finite_range _))
    fun _ => (of_list_lem_24 _ _).union aux_sym_9634
  haveI := C.finite
  have hN := fun x => (h1 x).2
  have aux_sym_5928 := fun i => h3 (b i 1) (Or.inr ⟨(i, 1), rfl⟩) (b i 3) (Or.inr ⟨(i, 3), rfl⟩)
  have hd : ∀ x, Nonempty (C.S x).Dir := fun x => ⟨c.up x⟩
  have ce := fun i => aux_eq_lem_10160 C (k i) fun _ => Or.inr (hE i 0 0).2.2.2
  have h_step_8034 : ∀ x {y : K}, ‖y‖ < 1 → (C.S x).aux_sym_6643 (algebraMap K F y) < 1 := fun x y h =>
    lt_of_not_ge fun z => h.not_ge (by simpa using (hN x 1 y).1 (by simpa using z))
  have aux_sym_9805 : ∀ {x y z : K}, ‖x - y‖ < 1 → ‖y - z‖ < 1 → ‖x - z‖ < 1 := fun h h' => by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
    rwa [sub_add_sub_cancel] at this
  have sub : ∀ δ, aux_sym_4461.aux_sym_10853 D δ a (algebraMap K F ζ) ⊆ aux_sym_4461.aux_sym_10853 D δ a (algebraMap K F ζ) ∪ E :=
    fun _ => Set.subset_union_left
  obtain ⟨X, -, hO | ⟨i, L, hF⟩⟩ := hP K F D a ζ _ (complexDef_447 C sub) hζ hs ms Set.subset_union_left (complexDef_62 c sub)
  · replace hO : ∀ x d, aux_sym_4461.AuxStruct21 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F ζ) X := hO
    have aux_sym_3836 := aux_sym_5928 0
    have hw0 := hw 0
    have h_step_18726 := hz 0
    have h_step_4308 := fun j l => (hE 0 j l).2.1
    rw [aux_sym_3389] at aux_sym_3836 hw0 h_step_18726 h_step_4308
    obtain ⟨y, hy⟩ := aux_sym_3836 _ hw0
    have hX : ∀ x, (C.S x).aux_sym_6643 (algebraMap K F (k 0)) ^ 2 = X := fun x => by
      obtain ⟨g1, g2⟩ := eq_of_valuation_lem_73 p1 p2 (C.S y) h_step_38197 hs (hd y) (hO y) hw0 hy
      rw [ce, ← ce 0 y, ← (h_step_18726.aux_decl_377 hy).aux_sym_2 (hs.ne 3) g1, g2]
    have mv : ∀ {aux_sym_5344 aux_sym_6362 : Fin 4 → K} {v : Valuation F Γ}, (∀ y : K, ‖y‖ < 1 → v (algebraMap K F y) < 1) →
        valuationDerivationAlgHomDef D a (k 0) aux_sym_5344 v → (∀ i, ‖aux_sym_5344 i - aux_sym_6362 i‖ < 1) → valuationDerivationAlgHomDef D a (k 0) aux_sym_6362 v := fun aux_sym_6589 h r i j hi hj => by
      convert Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h i j hi hj) (aux_sym_6589 _ (r j))) (aux_sym_6589 _ (r i)) using 2
      simp only [map_sub]; ring
    obtain ⟨⟨aux_sym_5344, aux_sym_9222, t0, aux_sym_4070⟩, h_step_7003⟩ := aux_sym_741 K F D _ _ C {aux_sym_5344 : Fin 4 → K // aux_sym_5344 3 = 0 ∧ aux_sym_5344 0 = aux_sym_5344 1 + aux_sym_5344 2 ∧ ∀ i, ‖aux_sym_5344 i‖ ≤ 1}
      (fun x θ => valuationDerivationAlgHomDef D a (k 0) θ.1 (C.S x).aux_sym_6643 ∧ ∀ d, valuationDerivationAlgHomDef D a (k 0) θ.1 ((C.S x).w d))
      (fun e θ => valuationDerivationAlgHomDef D a (k 0) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ∀ i, ‖θ.1 i - θ'.1 i‖ < 1)
      ⟨fun _ _ => by simp, fun h i => by rw [norm_sub_rev]; exact h i, fun h h' i => aux_sym_9805 (h i) (h' i)⟩
      (fun x _ _ h r => ⟨mv (fun _ => h_step_8034 x) h.1 r, fun d => mv (fun _ z => aux_lt_lem_684 _ d (h_step_8034 x z)) (h.2 d) r⟩)
      (fun x => by
        obtain ⟨aux_sym_5344, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_lem_5251 p1 p2 K F D (C.S x) a ζ X (k 0) h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
        exact ⟨⟨aux_sym_5344, a1, a2, a3⟩, ⟨aux_sym_6438, aux_sym_6135⟩, aux_sym_6135⟩)
      fun e e' θ θ' he s s' => aux_sym_5086 K F D _ _ C a (k 0) θ.1 θ'.1 e e' hs.ne h4 hN (fun _ i j => Or.inr (hE 0 i j).2.2.1)
        (fun _ i j => Or.inr (h_step_4308 i j)) θ.2.2.2 θ'.2.2.2 θ.2.1 θ'.2.1 θ.2.2.1 θ'.2.2.1 (fun q hq => eq_of_valuation_lem_257 h_step_38197
          (p1 K F D _ _ a _ X (aux_lt_lem_684 _ e'.2 aux_sym_7395) h_step_38197 hs (hO e'.1 e'.2)).1 q.1 q.2 hq) he s s'
    have go := fun x => aux_lem_6566 p1 p2 aux_lem_4787 K F D (C.S x) a ζ X (k 0) aux_sym_5344 h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
      aux_sym_9222 t0 aux_sym_4070 (h_step_7003 x).1 (h_step_7003 x).2
    obtain ⟨v, aux_sym_6589⟩ := IsAlgClosed.exists_pow_nat_eq (aux_sym_5344 2 / aux_sym_5344 1) (by norm_num : 0 < 8)
    obtain ⟨g1, -, -, -, g2⟩ := go y ⟨_, hw0, hy⟩
    obtain ⟨v1, v2, -⟩ := g2 v aux_sym_6589
    refine ⟨0, k 0 * aux_sym_5344 1, of_alg_hom_lem_138 C.S W hf hc hs (mul_ne_zero (h_step_18726.aux_sym_82 hs) fun z => by simp [z] at g1) hN aux_sym_3836
      fun x hx => ⟨(go x hx).2.1 3, (go x hx).2.2.1, (go x hx).2.2.2.1⟩, Or.inl ⟨v, v1, v2, ?_, ?_⟩⟩ <;> rw [v1]
    · exact aux_lem_10626 C.S hN aux_sym_3836 fun x hx => ((go x hx).2.2.2.2 v aux_sym_6589).2.2.1
    · exact aux_lem_10626 C.S hN aux_sym_3836 fun x hx => ((go x hx).2.2.2.2 v aux_sym_6589).2.2.2
  · have aux_sym_3399 := aux_sym_403 K F D a ζ _ (complexDef_447 C sub) X L i h2 hζ hf hc hs ms Set.subset_union_left (complexDef_62 c sub) hN hR h_step_24630 h_step_46992
      hF (h_step_5525 K F D a ζ _ (complexDef_447 C sub) hζ hs ms Set.subset_union_left (complexDef_62 c sub) X i L hF)
    have e : aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a = b i := by rw [hb]
    rw [e] at hF aux_sym_3399
    replace hF : ∀ x, aux_sym_4461.Flat (C.S x) (b i) X ∧ aux_sym_4461.auxDef_11277 (C.S x) (b i) L := hF
    have s := aux_sym_6682 i
    have aux_sym_4257 := fun x => (C.S x).aux_sym_6643.ne_zero_iff.2 (s.ne 3)
    have aux_sym_4045 : ∀ x, (∃ w ∈ AuxNs417 K (b i 1 / b i 3), (C.S x).aux_sym_6643.IsEquiv w) →
        (∀ j, (C.S x).aux_sym_6643 (b i j) = aux_sym_4 (C.S x).aux_sym_6643 (b i)) ∧ aux_sym_2 D (C.S x).aux_sym_6643 (b i) = L ∧
        (C.S x).aux_sym_6643 (b i 2 / b i 3 - 1) < 1 ∧ (C.S x).aux_sym_6643 (b i 0 / b i 3 - b i 1 / b i 3) < 1 := by
      rintro x ⟨w, hw, he⟩
      have t1 := he.eq_one_iff_eq_one.2 (eq_of_valuation_lem_109 hw)
      rw [map_div₀, div_eq_one_iff_eq (aux_sym_4257 x)] at t1
      obtain ⟨σ, hσ, -⟩ := (hF x).1.2.2.1.1
      obtain ⟨g1, g2⟩ := lt_of_derivation_lem_25 _ D _ s.ne s.eq t1 σ hσ
      have aux_sym_8244 := (hF x).2.1
      rw [aux_sym_4461.auxDef_189, aux_sym_43, g1 0, g1 1, g1 2, g1 3, max_self, min_self, div_self (g1 3 ▸ aux_sym_4257 x), div_one] at aux_sym_8244
      exact ⟨g1, aux_sym_8244, aux_lt_lem_1136 _ aux_sym_7395 s.ne s.eq g1 g2⟩
    obtain ⟨y, hy⟩ := aux_sym_5928 i _ (hw i)
    have hL : ∀ x, (C.S x).aux_sym_6643 (algebraMap K F (k i)) = L := fun x => by
      obtain ⟨g1, g2, -⟩ := aux_sym_4045 y ⟨_, hw i, hy⟩
      rw [ce, ← ce i y, ← ((hz i).aux_decl_377 hy).aux_sym_2 (s.ne 3) (g1 3), g2]
    obtain ⟨⟨m, m1⟩, hm⟩ := aux_sym_741 K F D _ _ C {m : K // ‖m‖ = 1} (fun x θ => valuationDerivationAlgHomDef_3 D (b i) (k i) θ.1 (C.S x).aux_sym_6643)
      (fun e θ => valuationDerivationAlgHomDef_3 D (b i) (k i) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ‖θ.1 - θ'.1‖ < 1)
      ⟨fun _ => by simp, fun h => by rwa [norm_sub_rev], aux_sym_9805⟩
      (fun x _ _ h r j l a1 a2 a3 aux_sym_6438 => by
        convert Valuation.map_add_lt _ (h j l a1 a2 a3 aux_sym_6438) (h_step_8034 x r) using 2
        rw [map_sub]; ring)
      (fun x => by
        obtain ⟨m, a1, a2, a3⟩ := sf K F D (C.S x) (b i) X L (k i) s (hN x) (hd x) (hF x).1 (hF x).2 (hL x)
        exact ⟨⟨m, a1⟩, a2, a3⟩)
      fun e e' θ θ' he s1 s2 => aux_sym_2110 K F D _ _ C (b i) (k i) θ.1 θ'.1 e e' s.ne h4 hN (fun _ j l => Or.inr (hE i j l).1)
        (fun _ j l => Or.inr (hE i j l).2.1) θ.2.le θ'.2.le he s1 s2
    have m0 : m ≠ 0 := fun z => by simp [z] at m1
    have aux_sym_5270 := (hz i).aux_sym_82 s
    refine ⟨i, k i * m, ?_⟩
    rw [e]
    refine ⟨of_alg_hom_lem_138 C.S W hf hc s (mul_ne_zero aux_sym_5270 m0) hN (aux_sym_5928 i) fun x hx => ?_,
      Or.inr ⟨⟨aux_lem_10626 C.S hN (aux_sym_5928 i) fun x hx => (aux_sym_4045 x hx).2.2.1,
        aux_lem_10626 C.S hN (aux_sym_5928 i) fun x hx => (aux_sym_4045 x hx).2.2.2⟩, aux_sym_3399⟩⟩
    obtain ⟨g1, g2, -⟩ := aux_sym_4045 x hx
    have aux_sym_3055 : (C.S x).aux_sym_6643 (algebraMap K F m) = 1 := le_antisymm (by simpa using (hN x m 1).2 (by simp [m1]))
      (by simpa using (hN x 1 m).2 (by simp [m1]))
    have one : ∀ j, (C.S x).aux_sym_6643 (b i j / b i 3) = 1 := fun j => by rw [map_div₀, g1 j, ← g1 3, div_self (aux_sym_4257 x)]
    refine ⟨g1 3, fun j l => ?_, ?_⟩
    · rw [map_mul, map_mul, aux_sym_3055, mul_one, hL, ← g2]; exact aux_lem_31275 (s.ne 3) (g1 3) j l
    · have aux_sym_8244 := hm x 0 2 (Or.inl rfl) (Or.inl rfl) (by rw [g1 0, g1 1, max_self]) (by rw [g1 2, g1 3, max_self])
      have := s.ne 0; have := s.ne 2; have := s.ne 3
      have := (map_ne_zero (algebraMap K F)).2 aux_sym_5270; have := (map_ne_zero (algebraMap K F)).2 m0
      rw [show aux_sym_68 D (b i) 2 0 / (b i 3 ^ 2 * algebraMap K F (k i * m)) - b i 0 / b i 3 * (b i 2 / b i 3) =
        (derivationAlgHomDef_20 D (b i) (k i) 0 2 - algebraMap K F m) * (b i 0 / b i 3) * (b i 2 / b i 3) / algebraMap K F m by
          rw [derivationAlgHomDef_20, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, aux_sym_3055, mul_one, mul_one, div_one]
      exact aux_sym_8244

end aux_sym_5167.AuxNs1900
