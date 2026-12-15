import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart2
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart4
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmetic1752
import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart7
import Proofs.CombinatoricsGraph.CoreArithmeticNs2938PolySuppCoeff

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

def CoreArithmeticNs3856.NormStruct6 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (X L : Γ) (linear_recurrence_eq_lem_476 : K),
  ArtinGaloisNs1284.CoreArithmeticOneNs D b → FinPlaceDetStruct K S.polynomial_rings_lt_lem_158 → Nonempty S.Dir → ArtinGaloisNs1284.Flat S b X → ArtinGaloisNs1284.IsArtinGaloisExistsPred454 S b L →
  S.polynomial_rings_lt_lem_158 (algebraMap K F linear_recurrence_eq_lem_476) = L → ∃ c : K, ‖c‖ = 1 ∧ IsCoreArithmeticEqZeroPred42 D b linear_recurrence_eq_lem_476 c S.polynomial_rings_lt_lem_158 ∧ ∀ d, IsCoreArithmeticEqZeroPred42 D b linear_recurrence_eq_lem_476 c (S.w d)

theorem prod_eq_lem_160 {F : Type} [Field F] (N : ℕ) (L : List F) : (IsPolynomialRingsLePred30 N L).Finite := by
  refine ((Set.Finite.pi' fun _ : Fin L.length => Set.finite_Icc (-(N : ℤ)) N).image
    fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F} {T T' : (F → F) → Set F}
theorem core_arithmetic_subset_lem_52 (a : Fin 4 → F) : (ArtinGaloisNs1284.ArtinGaloisStruct12 D a).Finite := by
  refine (Set.finite_iUnion fun q : Fin 4 × Fin 4 => Set.toFinite
    ({a q.1, a q.1 ^ 8 + a q.2 ^ 8, a q.1 ^ 8 - a q.2 ^ 8, mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2} : Set F)).subset ?_
  rintro g ⟨i, j, h⟩
  exact Set.mem_iUnion.2 ⟨(i, j), h⟩
def coreArithmeticDef_2064 (C : Complex 2 K F D B T) (h : ∀ δ, T' δ ⊆ T δ) : Complex 2 K F D B T' where
  V := C.V
  finite := C.finite
  root := C.root
  S := C.S
  Edge := C.Edge
  symm := C.symm
  kinds x d := (C.kinds x d).imp id (Or.imp id fun ⟨n, hn, u, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ =>
    ⟨n, hn, u, a1, a2, a3, polynomial_rings_le_lem_1128, fun g hg => polynomial_rings_le_lem_1056 g (h _ hg)⟩)
  edge e e' he := ⟨(C.edge e e' he).1, (C.edge e e' he).2.imp fun _ b => ⟨b.1, fun g hg => b.2 g (h _ hg)⟩⟩
  conn := C.conn
def coreArithmeticDef_310 {C : Complex 2 K F D B T} (c : Core C) (h : ∀ δ, T' δ ⊆ T δ) : Core (coreArithmeticDef_2064 C h) where
  core := c.core
  up := c.up
  coreArithmeticDef_2112 := c.coreArithmeticDef_2112
  height := c.height
  side := c.side
  full := c.full
  marks u hu hg := by
    obtain ⟨x, d, m⟩ := c.marks u hu hg
    exact ⟨x, d, fun g hg => m.1 g (h _ hg), m.2⟩
theorem val_eq_lem_290 (C : Complex 2 K F D B T) (k : K) (h : ∀ δ, algebraMap K F k ∈ T δ) (x : C.V) :
    (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F k) = (C.S C.root).polynomial_rings_lt_lem_158 (algebraMap K F k) := by
  induction C.conn x with
  | refl => rfl
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    obtain ⟨len, -, b⟩ := (C.edge _ _ s).2
    have mvpoly_poly_eq_lem_1986 : matrixLinearDef_900 ((C.S z).w d' (algebraMap K F k)) = matrixLinearDef_900 ((C.S y).w d (algebraMap K F k)) -
      len * IsPolynomialRingsIffPred48 ((C.S y).w d (algebraMap K F k)) := (b _ (h _)).2.1
    rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S y).size, (C.S z).size] at mvpoly_poly_eq_lem_1986
    rw [← ih]
    rcases eq_or_ne (algebraMap K F k) 0 with e | e
    · simp [e]
    · have c1 := (C.S z).polynomial_rings_lt_lem_158.ne_zero_iff.2 e
      have matrix_linear_eq_lem_12938 := (C.S y).polynomial_rings_lt_lem_158.ne_zero_iff.2 e
      exact le_antisymm ((artin_galois_le_of_val_lem c1 matrix_linear_eq_lem_12938).2 (Or.inr ⟨mvpoly_poly_eq_lem_1986, by rw [(C.S y).prop_fld_810, (C.S z).prop_fld_810]⟩))
        ((artin_galois_le_of_val_lem matrix_linear_eq_lem_12938 c1).2 (Or.inr ⟨mvpoly_poly_eq_lem_1986.symm, by rw [(C.S y).prop_fld_810, (C.S z).prop_fld_810]⟩))
def MatrixLinearNs466 (D : Derivation K F F) (b : Fin 4 → F) (k : K) (w : Valuation F Γ) : Prop :=
  (∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ w (algebraMap K F k * b 3 ^ 2)) ∧ ∃ i j, w (algebraMap K F k * b 3 ^ 2) ≤ w (mvpoly_poly_coeff_ne_zero_lem D b i j)
variable {b : Fin 4 → F} {k : K} {w w' : Valuation F Γ}
theorem MatrixLinearNs466.absDef_28 (h : MatrixLinearNs466 D b k w) (e : w'.IsEquiv w) : MatrixLinearNs466 D b k w' :=
  ⟨fun i j => (e _ _).2 (h.1 i j), h.2.imp fun _ z => z.imp fun _ z => (e _ _).2 z⟩
theorem MatrixLinearNs466.tensor_liouville_eq_lem (h : MatrixLinearNs466 D b k w) (h0 : b 3 ≠ 0) (h3 : w (b 3) = norm_le_lem w b) : tensor_liouville_eq_lem D w b = w (algebraMap K F k) := by
  obtain ⟨h1, i, j, h2⟩ := h
  rw [CoreArithmeticNs2070.tensor_liouville_eq_lem, ← h3, div_eq_iff (pow_ne_zero 2 (w.ne_zero_iff.2 h0)), ← map_pow, ← map_mul]
  exact le_antisymm (Finset.sup_le fun q _ => h1 q.1 q.2) (h2.trans
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (i, j))))
theorem MatrixLinearNs466.matrix_linear_ne_zero_of_matrix_lem_2 (h : MatrixLinearNs466 D b k w) (s : ArtinGaloisNs1284.CoreArithmeticOneNs D b) : k ≠ 0 := by
  rintro rfl
  exact s.core_arithmetic_exists_lem_1016 0 1 (by decide) (by simpa using h.1 0 1)
theorem core_arithmetic_exists_lem_498 (S : CoreArithmeticNs212 2 K F D) (h0 : b 3 ≠ 0) : ∃ k, MatrixLinearNs466 D b k S.polynomial_rings_lt_lem_158 := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)
  obtain ⟨k, hk⟩ := S.scale (mvpoly_poly_coeff_ne_zero_lem D b i j / b 3 ^ 2)
  rw [map_div₀, div_eq_iff (S.polynomial_rings_lt_lem_158.ne_zero_iff.2 (pow_ne_zero 2 h0)), ← map_mul] at hk
  exact ⟨k, fun i' j' => (h (i', j')).trans hk.le, i, j, hk.ge⟩
theorem artin_galois_le_lem_3524 (h0 : b 3 ≠ 0) (h3 : w (b 3) = norm_le_lem w b) (i j : Fin 4) : w (mvpoly_poly_coeff_ne_zero_lem D b i j / b 3 ^ 2) ≤ tensor_liouville_eq_lem D w b := by
  rw [map_div₀, map_pow, h3, CoreArithmeticNs2070.tensor_liouville_eq_lem, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (i, j))) le_rfl
end

variable {K F : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  {D : Derivation K F F}
theorem core_arithmetic_eq_lem_5122 (p1 : CoreArithmeticNs3856.PolynomialRingsNs244) (p2 : CoreArithmeticNs3856.BinaryPolynomial) (S : CoreArithmeticNs212 2 K F D) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h_eq_hyp_6650 : ζ ^ 8 = -1) (hs : ArtinGaloisNs1284.CoreArithmeticOneNs D a) (hd : Nonempty S.Dir) (hO : ∀ d, ArtinGaloisNs1284.CoreArithmeticNs96 D (S.w d) (S.δ d) a ζ X)
    {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K (a 1 / a 3)) (he : S.polynomial_rings_lt_lem_158.IsEquiv w) :
    S.polynomial_rings_lt_lem_158 (a 3) = norm_le_lem S.polynomial_rings_lt_lem_158 a ∧ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 = X := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have up : ∀ d i, S.w d (a i) = norm_le_lem (S.w d) a → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := fun d i h => by
    obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_402 S.polynomial_rings_lt_lem_158 a
    exact le_antisymm (core_arithmetic_le_lem_2832 _ _ _) (hk ▸ abs_ne_zero_lem_330 S d (h ▸ core_arithmetic_le_lem_2832 _ _ _))
  have prop_fld_2 : ∀ m, S.polynomial_rings_lt_lem_158 (a m) ≠ norm_le_lem S.polynomial_rings_lt_lem_158 a → ∀ d i, i ≠ m → S.w d (a i) = norm_le_lem (S.w d) a := fun m h d i hi => by
    have := core_arithmetic_eq_lem_14490 h_eq_hyp_6650 (p1 K F D _ _ a _ X (core_arithmetic_lt_lem_446 S d norm_ne_zero_lem_56) h_eq_hyp_6650 hs (hO d)).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (up d m (b.symm.trans this))).elim
  have t1 : S.polynomial_rings_lt_lem_158 (a 1) = S.polynomial_rings_lt_lem_158 (a 3) := by
    have := he.eq_one_iff_eq_one.2 (core_arithmetic_eq_lem_7106 hw)
    rwa [map_div₀, div_eq_one_iff_eq (S.polynomial_rings_lt_lem_158.ne_zero_iff.2 (hs.ne 3))] at this
  have h3 : S.polynomial_rings_lt_lem_158 (a 3) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by_contra fun h => h (t1.symm.trans (up hd.some 1 (prop_fld_2 3 h _ 1 (by decide))))
  have all : ∀ m, S.polynomial_rings_lt_lem_158 (a m) = norm_le_lem S.polynomial_rings_lt_lem_158 a := fun m => by_contra fun h => by
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀, prop_fld_2 m h d 1 (fun z => h (z ▸ t1.trans h3)), ← prop_fld_2 m h d 3 (fun z => h (z ▸ h3)),
        div_self ((S.w d).ne_zero_iff.2 (hs.ne 3))]
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 hc).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨e, matrix_linear_eq_zero_lem_1192⟩ := core_arithmetic_exists_lem_206 K F D S ((core_arithmetic_subset_lem_52 (D := D) a).toFinset.erase 0) (Finset.notMem_erase _ _) hd
  have cmp : ∀ g ∈ ArtinGaloisNs1284.ArtinGaloisStruct12 D a, S.w e g = S.polynomial_rings_lt_lem_158 g := fun g hg => by
    rcases eq_or_ne g 0 with rfl | matrixLinearDef_936
    · simp
    · exact core_arithmetic_eq_lem_6794 S e (matrix_linear_eq_zero_lem_1192 g (Finset.mem_erase.2 ⟨matrixLinearDef_936, (Set.Finite.mem_toFinset _).2 hg⟩))
  have c1 : ∀ i, S.w e (a i) = S.polynomial_rings_lt_lem_158 (a i) := fun i => cmp _ ⟨i, i, Or.inl rfl⟩
  have matrix_linear_eq_lem_12938 : norm_le_lem (S.w e) a = norm_le_lem S.polynomial_rings_lt_lem_158 a := by simp only [norm_le_lem, c1]
  have combinatoricsGraphDef_634 : ∀ i j, S.w e (mvpoly_poly_coeff_ne_zero_lem D a i j) = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) := fun i j => cmp _ ⟨i, j, Or.inr (Or.inr (Or.inr rfl))⟩
  have b := (p2 K F D _ _ a _ X (core_arithmetic_lt_lem_446 S e norm_ne_zero_lem_56) h_eq_hyp_6650 hs (hO e) fun i => by rw [c1, matrix_linear_eq_lem_12938, all]).2.1
  simp only [tensor_liouville_eq_lem, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634] at b ⊢
  exact ⟨h3, b⟩
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem core_arithmetic_prop_lem_2354 {V : Type} [Finite V] (S : V → CoreArithmeticNs212 2 K F D) {b : Fin 4 → F} {l : K} (W : ArtinGaloisNs1284.MatrixLinearNs758) (hf : IsDerivNormExistsPred D)
    (hc : MatrixLinearNs232 K F) (s : ArtinGaloisNs1284.CoreArithmeticOneNs D b) (convexMeasureDef_642 : l ≠ 0) (hN : ∀ x, FinPlaceDetStruct K (S x).polynomial_rings_lt_lem_158)
    (polynomial_rings_iff_lem_290 : ∀ w ∈ PolynomialRingsNs106 K (b 1 / b 3), ∃ x, (S x).polynomial_rings_lt_lem_158.IsEquiv w)
    (h : ∀ x, (∃ w ∈ PolynomialRingsNs106 K (b 1 / b 3), (S x).polynomial_rings_lt_lem_158.IsEquiv w) → (S x).polynomial_rings_lt_lem_158 (b 3) = norm_le_lem (S x).polynomial_rings_lt_lem_158 b ∧
      (∀ i j, (S x).polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b i j / b 3 ^ 2) ≤ (S x).polynomial_rings_lt_lem_158 (algebraMap K F l)) ∧
      (S x).polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 2 0 / (b 3 ^ 2 * algebraMap K F l) - b 0 / b 3 * (b 2 / b 3)) < 1) :
    ConvexMeasureNs30 D (fun j => b j / b 3) l := by
  have le : ∀ g, (∀ x, (∃ w ∈ PolynomialRingsNs106 K (b 1 / b 3), (S x).polynomial_rings_lt_lem_158.IsEquiv w) → (S x).polynomial_rings_lt_lem_158 g ≤ 1) → Le K (b 1 / b 3) g 1 :=
    fun g z => by simpa using norm_prop_lem_6 S (c := 1) hN polynomial_rings_iff_lem_290 fun x hx => by simpa using z x hx
  refine ⟨hf, hc, core_arithmetic_eq_lem_10578 s, core_arithmetic_prop_lem_958 hf W (core_arithmetic_eq_lem_10578 s), div_self (s.ne 3), convexMeasureDef_642,
    fun i j => ⟨le _ fun x hx => ?_, le _ fun x hx => ?_⟩, core_arithmetic_prop_lem_1254 S hN polynomial_rings_iff_lem_290 fun x hx => ?_⟩
  · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S x).polynomial_rings_lt_lem_158.ne_zero_iff.2 (s.ne 3))), (h x hx).1]
    exact core_arithmetic_le_lem_2832 _ _ _
  · rw [polynomialRingsDef_1072, core_arithmetic_eq_lem_2282 b (s.ne 3), map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((S x).polynomial_rings_lt_lem_158.ne_zero_iff.2 ((map_ne_zero _).2 convexMeasureDef_642)))]
    exact (h x hx).2.1 j i
  · rw [polynomialRingsDef_1072, core_arithmetic_eq_lem_2282 b (s.ne 3), div_div]
    exact (h x hx).2.2

theorem core_arithmetic_prop_lem_392 (p1 : CoreArithmeticNs3856.PolynomialRingsNs244) (p2 : CoreArithmeticNs3856.BinaryPolynomial) (sf : CoreArithmeticNs3856.NormStruct6) (abelianHeightsDef_16 : CoreArithmeticNs3856.NormStruct28) (matrix_deriv_coeff_eq_lem : CoreArithmeticNs3856.CombinatoricsGraphNs26)
    (coreArithmeticDef_570 : CoreArithmeticNs3856.NormStruct18) (sumZmodDef_10 : CoreArithmeticNs3856.NormStruct14) : IsMatrixLinearEqPred1262 := by
  intro hR h_card_hyp_78 h_eq_hyp_8192 W hP h_eq_hyp_934 K F _ _ _ _ _ _ D a ζ h2 hζ hf hc hW hs
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_eq_hyp_6650 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Fin 4 → F, b = fun i => ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a := ⟨_, rfl⟩
  have artin_galois_le_lem_2234 : ∀ i, ArtinGaloisNs1284.CoreArithmeticOneNs D (b i) := fun i => hb ▸ core_arithmetic_prop_lem_1364 h_eq_hyp_6650 (D.map_algebraMap ζ) hs i
  have matrix_linear_eq_lem_4104 : b 0 = a := by rw [hb]; rfl
  have ms := core_arithmetic_prop_lem_958 hf W hs
  have hk : ∀ i, ∃ k, ∃ w ∈ PolynomialRingsNs106 K (b i 1 / b i 3), MatrixLinearNs466 D (b i) k w := fun i => by
    obtain ⟨C, ⟨c⟩, h1, -⟩ := hW {1, b i 1 / b i 3} (fun _ => {b i 1 / b i 3}) (Set.toFinite _) fun _ => Set.toFinite _
    obtain ⟨x, hx⟩ := CoreArithmeticNs2938.combinatorics_graph_exists_lem_354 C c (fun x => (h1 x).2) (Or.inl rfl) (Or.inr rfl) (fun _ => rfl) fun z => by
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at z
      exact (artin_galois_le_lem_2234 i).core_arithmetic_exists_lem_1016 3 1 (by decide)
        ((mul_eq_zero.1 z).resolve_left (pow_ne_zero 2 (inv_ne_zero ((artin_galois_le_lem_2234 i).ne 3))))
    obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_498 (C.S x) ((artin_galois_le_lem_2234 i).ne 3)
    exact ⟨k, _, hx, hk⟩
  choose k w hw hz using hk
  obtain ⟨E, artinGaloisDef_1418, hE⟩ : ∃ E : Set F, E.Finite ∧ ∀ i j l, coreArithmeticDef_1752 D (b i) (k i) j l ∈ E ∧ b i j / b i l ∈ E ∧
      la D a j l / algebraMap K F (k 0) ∈ E ∧ algebraMap K F (k i) ∈ E :=
    ⟨_, Set.finite_iUnion fun q : Fin 3 × Fin 4 × Fin 4 => Set.toFinite ({coreArithmeticDef_1752 D (b q.1) (k q.1) q.2.1 q.2.2,
      b q.1 q.2.1 / b q.1 q.2.2, la D a q.2.1 q.2.2 / algebraMap K F (k 0), algebraMap K F (k q.1)} : Set F),
      fun i j l => ⟨Set.mem_iUnion.2 ⟨(i, j, l), Or.inl rfl⟩, Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inl rfl)⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inl rfl))⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inr rfl))⟩⟩⟩
  obtain ⟨C, ⟨c⟩, h1, h3, h4⟩ := hW (ArtinGaloisNs1284.ArtinGaloisStruct12 D a ∪ Set.range fun q : Fin 3 × Fin 4 => b q.1 q.2)
    (fun δ => ArtinGaloisNs1284.sum_eq_lem_2612 D δ a (algebraMap K F ζ) ∪ E) ((core_arithmetic_subset_lem_52 a).union (Set.finite_range _))
    fun _ => (prod_eq_lem_160 _ _).union artinGaloisDef_1418
  haveI := C.finite
  have hN := fun x => (h1 x).2
  have polynomial_rings_iff_lem_290 := fun i => h3 (b i 1) (Or.inr ⟨(i, 1), rfl⟩) (b i 3) (Or.inr ⟨(i, 3), rfl⟩)
  have hd : ∀ x, Nonempty (C.S x).Dir := fun x => ⟨c.up x⟩
  have ce := fun i => val_eq_lem_290 C (k i) fun _ => Or.inr (hE i 0 0).2.2.2
  have h_step_hyp_9140 : ∀ x {y : K}, ‖y‖ < 1 → (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F y) < 1 := fun x y h =>
    lt_of_not_ge fun z => h.not_ge (by simpa using (hN x 1 y).1 (by simpa using z))
  have det_eq_lem_342 : ∀ {x y z : K}, ‖x - y‖ < 1 → ‖y - z‖ < 1 → ‖x - z‖ < 1 := fun h h' => by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
    rwa [sub_add_sub_cancel] at this
  have sub : ∀ δ, ArtinGaloisNs1284.sum_eq_lem_2612 D δ a (algebraMap K F ζ) ⊆ ArtinGaloisNs1284.sum_eq_lem_2612 D δ a (algebraMap K F ζ) ∪ E :=
    fun _ => Set.subset_union_left
  obtain ⟨X, -, hO | ⟨i, L, hF⟩⟩ := hP K F D a ζ _ (coreArithmeticDef_2064 C sub) hζ hs ms Set.subset_union_left (coreArithmeticDef_310 c sub)
  · replace hO : ∀ x d, ArtinGaloisNs1284.CoreArithmeticNs96 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F ζ) X := hO
    have IsNormLePred22 := polynomial_rings_iff_lem_290 0
    have hw0 := hw 0
    have h_step_hyp_21172 := hz 0
    have h_step_hyp_4904 := fun j l => (hE 0 j l).2.1
    rw [matrix_linear_eq_lem_4104] at IsNormLePred22 hw0 h_step_hyp_21172 h_step_hyp_4904
    obtain ⟨y, hy⟩ := IsNormLePred22 _ hw0
    have hX : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F (k 0)) ^ 2 = X := fun x => by
      obtain ⟨g1, g2⟩ := core_arithmetic_eq_lem_5122 p1 p2 (C.S y) h_eq_hyp_6650 hs (hd y) (hO y) hw0 hy
      rw [ce, ← ce 0 y, ← (h_step_hyp_21172.absDef_28 hy).tensor_liouville_eq_lem (hs.ne 3) g1, g2]
    have mv : ∀ {mvpolyPolyDef_720 val_fld_3814 : Fin 4 → K} {v : Valuation F Γ}, (∀ y : K, ‖y‖ < 1 → v (algebraMap K F y) < 1) →
        IsCoreArithmeticLtPred D a (k 0) mvpolyPolyDef_720 v → (∀ i, ‖mvpolyPolyDef_720 i - val_fld_3814 i‖ < 1) → IsCoreArithmeticLtPred D a (k 0) val_fld_3814 v := fun core_arithmetic_eq_lem_15176 h r i j hi hj => by
      convert Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h i j hi hj) (core_arithmetic_eq_lem_15176 _ (r j))) (core_arithmetic_eq_lem_15176 _ (r i)) using 2
      simp only [map_sub]; ring
    obtain ⟨⟨mvpolyPolyDef_720, matrix_linear_le_lem_2088, t0, IsMatrixLinearExistsPred212⟩, h_step_hyp_7972⟩ := matrix_deriv_coeff_eq_lem K F D _ _ C {mvpolyPolyDef_720 : Fin 4 → K // mvpolyPolyDef_720 3 = 0 ∧ mvpolyPolyDef_720 0 = mvpolyPolyDef_720 1 + mvpolyPolyDef_720 2 ∧ ∀ i, ‖mvpolyPolyDef_720 i‖ ≤ 1}
      (fun x θ => IsCoreArithmeticLtPred D a (k 0) θ.1 (C.S x).polynomial_rings_lt_lem_158 ∧ ∀ d, IsCoreArithmeticLtPred D a (k 0) θ.1 ((C.S x).w d))
      (fun e θ => IsCoreArithmeticLtPred D a (k 0) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ∀ i, ‖θ.1 i - θ'.1 i‖ < 1)
      ⟨fun _ _ => by simp, fun h i => by rw [norm_sub_rev]; exact h i, fun h h' i => det_eq_lem_342 (h i) (h' i)⟩
      (fun x _ _ h r => ⟨mv (fun _ => h_step_hyp_9140 x) h.1 r, fun d => mv (fun _ z => core_arithmetic_lt_lem_446 _ d (h_step_hyp_9140 x z)) (h.2 d) r⟩)
      (fun x => by
        obtain ⟨mvpolyPolyDef_720, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := core_arithmetic_eq_lem_4042 p1 p2 K F D (C.S x) a ζ X (k 0) h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
        exact ⟨⟨mvpolyPolyDef_720, a1, a2, a3⟩, ⟨polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩, polynomial_rings_le_lem_1056⟩)
      fun e e' θ θ' he s s' => sumZmodDef_10 K F D _ _ C a (k 0) θ.1 θ'.1 e e' hs.ne h4 hN (fun _ i j => Or.inr (hE 0 i j).2.2.1)
        (fun _ i j => Or.inr (h_step_hyp_4904 i j)) θ.2.2.2 θ'.2.2.2 θ.2.1 θ'.2.1 θ.2.2.1 θ'.2.2.1 (fun q hq => core_arithmetic_eq_lem_14490 h_eq_hyp_6650
          (p1 K F D _ _ a _ X (core_arithmetic_lt_lem_446 _ e'.2 norm_ne_zero_lem_56) h_eq_hyp_6650 hs (hO e'.1 e'.2)).1 q.1 q.2 hq) he s s'
    have go := fun x => core_arithmetic_eq_lem_5048 p1 p2 core_arithmetic_exists_lem_206 K F D (C.S x) a ζ X (k 0) mvpolyPolyDef_720 h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
      matrix_linear_le_lem_2088 t0 IsMatrixLinearExistsPred212 (h_step_hyp_7972 x).1 (h_step_hyp_7972 x).2
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := IsAlgClosed.exists_pow_nat_eq (mvpolyPolyDef_720 2 / mvpolyPolyDef_720 1) (by norm_num : 0 < 8)
    obtain ⟨g1, -, -, -, g2⟩ := go y ⟨_, hw0, hy⟩
    obtain ⟨v1, v2, -⟩ := g2 v core_arithmetic_eq_lem_15176
    refine ⟨0, k 0 * mvpolyPolyDef_720 1, core_arithmetic_prop_lem_2354 C.S W hf hc hs (mul_ne_zero (h_step_hyp_21172.matrix_linear_ne_zero_of_matrix_lem_2 hs) fun z => by simp [z] at g1) hN IsNormLePred22
      fun x hx => ⟨(go x hx).2.1 3, (go x hx).2.2.1, (go x hx).2.2.2.1⟩, Or.inl ⟨v, v1, v2, ?_, ?_⟩⟩ <;> rw [v1]
    · exact core_arithmetic_prop_lem_1254 C.S hN IsNormLePred22 fun x hx => ((go x hx).2.2.2.2 v core_arithmetic_eq_lem_15176).2.2.1
    · exact core_arithmetic_prop_lem_1254 C.S hN IsNormLePred22 fun x hx => ((go x hx).2.2.2.2 v core_arithmetic_eq_lem_15176).2.2.2
  · have log_eventually_lem_8 := abelianHeightsDef_16 K F D a ζ _ (coreArithmeticDef_2064 C sub) X L i h2 hζ hf hc hs ms Set.subset_union_left (coreArithmeticDef_310 c sub) hN hR h_card_hyp_78 h_eq_hyp_8192
      hF (h_eq_hyp_934 K F D a ζ _ (coreArithmeticDef_2064 C sub) hζ hs ms Set.subset_union_left (coreArithmeticDef_310 c sub) X i L hF)
    have e : ArtinGaloisNs1284.lin_indep_exists_lem (algebraMap K F ζ) i a = b i := by rw [hb]
    rw [e] at hF log_eventually_lem_8
    replace hF : ∀ x, ArtinGaloisNs1284.Flat (C.S x) (b i) X ∧ ArtinGaloisNs1284.IsArtinGaloisExistsPred454 (C.S x) (b i) L := hF
    have s := artin_galois_le_lem_2234 i
    have matrix_linear_ne_zero_lem_334 := fun x => (C.S x).polynomial_rings_lt_lem_158.ne_zero_iff.2 (s.ne 3)
    have convexMeasureDef_320 : ∀ x, (∃ w ∈ PolynomialRingsNs106 K (b i 1 / b i 3), (C.S x).polynomial_rings_lt_lem_158.IsEquiv w) →
        (∀ j, (C.S x).polynomial_rings_lt_lem_158 (b i j) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 (b i)) ∧ tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 (b i) = L ∧
        (C.S x).polynomial_rings_lt_lem_158 (b i 2 / b i 3 - 1) < 1 ∧ (C.S x).polynomial_rings_lt_lem_158 (b i 0 / b i 3 - b i 1 / b i 3) < 1 := by
      rintro x ⟨w, hw, he⟩
      have t1 := he.eq_one_iff_eq_one.2 (core_arithmetic_eq_lem_7106 hw)
      rw [map_div₀, div_eq_one_iff_eq (matrix_linear_ne_zero_lem_334 x)] at t1
      obtain ⟨σ, hσ, -⟩ := (hF x).1.2.2.1.1
      obtain ⟨g1, g2⟩ := core_arithmetic_lt_lem_114 _ D _ s.ne s.eq t1 σ hσ
      have coreArithmeticDef_2204 := (hF x).2.1
      rw [ArtinGaloisNs1284.sumDef_20, matrix_linear_eq_of_mvpoly_poly_lem_4, g1 0, g1 1, g1 2, g1 3, max_self, min_self, div_self (g1 3 ▸ matrix_linear_ne_zero_lem_334 x), div_one] at coreArithmeticDef_2204
      exact ⟨g1, coreArithmeticDef_2204, core_arithmetic_lt_lem_768 _ norm_ne_zero_lem_56 s.ne s.eq g1 g2⟩
    obtain ⟨y, hy⟩ := polynomial_rings_iff_lem_290 i _ (hw i)
    have hL : ∀ x, (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F (k i)) = L := fun x => by
      obtain ⟨g1, g2, -⟩ := convexMeasureDef_320 y ⟨_, hw i, hy⟩
      rw [ce, ← ce i y, ← ((hz i).absDef_28 hy).tensor_liouville_eq_lem (s.ne 3) (g1 3), g2]
    obtain ⟨⟨m, m1⟩, hm⟩ := matrix_deriv_coeff_eq_lem K F D _ _ C {m : K // ‖m‖ = 1} (fun x θ => IsCoreArithmeticEqZeroPred42 D (b i) (k i) θ.1 (C.S x).polynomial_rings_lt_lem_158)
      (fun e θ => IsCoreArithmeticEqZeroPred42 D (b i) (k i) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ‖θ.1 - θ'.1‖ < 1)
      ⟨fun _ => by simp, fun h => by rwa [norm_sub_rev], det_eq_lem_342⟩
      (fun x _ _ h r j l a1 a2 a3 polynomial_rings_le_lem_1128 => by
        convert Valuation.map_add_lt _ (h j l a1 a2 a3 polynomial_rings_le_lem_1128) (h_step_hyp_9140 x r) using 2
        rw [map_sub]; ring)
      (fun x => by
        obtain ⟨m, a1, a2, a3⟩ := sf K F D (C.S x) (b i) X L (k i) s (hN x) (hd x) (hF x).1 (hF x).2 (hL x)
        exact ⟨⟨m, a1⟩, a2, a3⟩)
      fun e e' θ θ' he s1 s2 => coreArithmeticDef_570 K F D _ _ C (b i) (k i) θ.1 θ'.1 e e' s.ne h4 hN (fun _ j l => Or.inr (hE i j l).1)
        (fun _ j l => Or.inr (hE i j l).2.1) θ.2.le θ'.2.le he s1 s2
    have m0 : m ≠ 0 := fun z => by simp [z] at m1
    have linear_recurrence_eq_lem_476 := (hz i).matrix_linear_ne_zero_of_matrix_lem_2 s
    refine ⟨i, k i * m, ?_⟩
    rw [e]
    refine ⟨core_arithmetic_prop_lem_2354 C.S W hf hc s (mul_ne_zero linear_recurrence_eq_lem_476 m0) hN (polynomial_rings_iff_lem_290 i) fun x hx => ?_,
      Or.inr ⟨⟨core_arithmetic_prop_lem_1254 C.S hN (polynomial_rings_iff_lem_290 i) fun x hx => (convexMeasureDef_320 x hx).2.2.1,
        core_arithmetic_prop_lem_1254 C.S hN (polynomial_rings_iff_lem_290 i) fun x hx => (convexMeasureDef_320 x hx).2.2.2⟩, log_eventually_lem_8⟩⟩
    obtain ⟨g1, g2, -⟩ := convexMeasureDef_320 x hx
    have abelianHeightsDef_260 : (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F m) = 1 := le_antisymm (by simpa using (hN x m 1).2 (by simp [m1]))
      (by simpa using (hN x 1 m).2 (by simp [m1]))
    have one : ∀ j, (C.S x).polynomial_rings_lt_lem_158 (b i j / b i 3) = 1 := fun j => by rw [map_div₀, g1 j, ← g1 3, div_self (matrix_linear_ne_zero_lem_334 x)]
    refine ⟨g1 3, fun j l => ?_, ?_⟩
    · rw [map_mul, map_mul, abelianHeightsDef_260, mul_one, hL, ← g2]; exact artin_galois_le_lem_3524 (s.ne 3) (g1 3) j l
    · have coreArithmeticDef_2204 := hm x 0 2 (Or.inl rfl) (Or.inl rfl) (by rw [g1 0, g1 1, max_self]) (by rw [g1 2, g1 3, max_self])
      have := s.ne 0; have := s.ne 2; have := s.ne 3
      have := (map_ne_zero (algebraMap K F)).2 linear_recurrence_eq_lem_476; have := (map_ne_zero (algebraMap K F)).2 m0
      rw [show mvpoly_poly_coeff_ne_zero_lem D (b i) 2 0 / (b i 3 ^ 2 * algebraMap K F (k i * m)) - b i 0 / b i 3 * (b i 2 / b i 3) =
        (coreArithmeticDef_1752 D (b i) (k i) 0 2 - algebraMap K F m) * (b i 0 / b i 3) * (b i 2 / b i 3) / algebraMap K F m by
          rw [coreArithmeticDef_1752, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, abelianHeightsDef_260, mul_one, mul_one, div_one]
      exact coreArithmeticDef_2204

end Arithmetic2.ArtinGaloisNs780
