import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField


namespace aux_sym_9452

theorem aux_eq_lem_13371 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ')
    (ho : aux_sym_9748 γ = aux_sym_9748 γ') : γ = γ' := by
  unfold aux_sym_6360 at hl
  unfold aux_sym_9748 at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem aux_le_lem_6271 {A A' M len : ℝ} {o : ℤ} (hlen : 0 < len) (h1 : A' = A - len * o)
    (h2 : A' ≤ M) (h3 : A = M) : 0 ≤ o := by
  have h4 : (0 : ℝ) ≤ len * o := by linarith
  have h5 : (0 : ℝ) ≤ (o : ℝ) := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hlen hneg]
  exact_mod_cast h5

theorem of_derivation_complex_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop)
    (hP : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ → P x → P x') (x0 : C.V) (h0 : P x0) (x : C.V) :
    P x := by
  have back : ∀ z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root z →
      P z → P C.root := by
    intro z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hz
      obtain ⟨d, d', he⟩ := hbc
      exact ih (hP _ _ _ _ (C.symm _ _ he) hz)
  have key : ∀ y z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      P y → P z := by
    intro y z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hy
      obtain ⟨d, d', he⟩ := hbc
      exact hP _ _ _ _ he (ih hy)
  exact key _ _ (C.conn x) (back _ (C.conn x0) h0)

theorem aux_ne_zero_lem_438 {X : Γ} (hX : X ≠ 0) (h_step_51372 : aux_sym_9748 X = 0) :
    X ^ 2 ≠ 0 ∧ aux_sym_9748 (X ^ 2) = 0 := by
  refine ⟨pow_ne_zero 2 hX, ?_⟩
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ),
      aux_sym_9748 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
    intro m
    unfold aux_sym_9748
    rw [dif_neg WithZero.coe_ne_zero]
    rfl
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hX
  rw [← WithZero.coe_pow, e, toAdd_pow]
  rw [e] at h_step_51372
  change -((2 • ofLex (Multiplicative.toAdd m)).2) = 0
  rw [Prod.smul_snd]
  have h2 : (ofLex (Multiplicative.toAdd m)).2 = 0 := by linarith
  rw [h2]
  simp

theorem alg_hom_eq_of_derivation_complex_lem (hT : auxDef_34) (hE : auxDef_2509) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (X : Γ) (hX : X ≠ 0) (h_step_51372 : aux_sym_9748 X = 0) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (h : aux_sym_5675 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2) :
    aux_sym_5675 D (C.S x').aux_sym_6643 (C.S x').δ0 a (algebraMap K F z) = X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hsq := aux_ne_zero_lem_438 hX h_step_51372
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  obtain ⟨g, hgt, h1, h2⟩ := (hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg' => (hg g hg').2.2)).1 _ (Set.mem_insert _ _)
  have h_step_17737 : (C.S x).w d g = X ^ 2 := h1.symm.trans h
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_17737
    exact hsq.1 h_step_17737.symm
  obtain ⟨ho, hl, -⟩ := hg g hgt
  have hd' : aux_sym_5675 D ((C.S x').w d') ((C.S x').δ d') a (algebraMap K F z) = X ^ 2 := by
    have aux_sym_5513 : (C.S x).δ d = (C.S x').δ d' := hδ
    rw [← aux_sym_5513, h2]
    apply aux_eq_lem_13371 (((C.S x').w d').ne_zero_iff.mpr hg0) hsq.1
    · rw [hl, h_step_17737, hsq.2]
      simp
    · rw [ho, h_step_17737, hsq.2]
      simp
  obtain ⟨h_step_10306, hdir⟩ := hT K F D (C.S x') a z X hz ha
  obtain ⟨-, hlg, -⟩ := hdir d'
  obtain ⟨aux_sym_6713, -, h3, -⟩ := (hE K F D (C.S x').aux_sym_6643 (C.S x').aux_sym_6643 (C.S x').δ0 a (algebraMap K F z)
    hz' ha (fun _ _ => Iff.rfl)).1 _ (Set.mem_insert _ _)
  apply aux_eq_lem_13371 h_step_10306 hsq.1
  · rw [← hlg, hd']
  · rw [h3, (C.S x').aux_sym_4058, hsq.2]

theorem alg_hom_iff_of_derivation_complex_lem (hE : auxDef_2509) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) (q : Fin 3 × Bool) :
    aux_sym_644 D ((C.S x).w d) ((C.S x).δ d) (aux_sym_78 a (algebraMap K F z) q) ↔
      aux_sym_644 D ((C.S x').w d') ((C.S x').δ d') (aux_sym_78 a (algebraMap K F z) q) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  have hmono := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (by rw [← map_pow, hz, map_neg, map_one]) ha (fun g hgt => (hg g hgt).2.2)
  have h := (hmono.2 q).1
  simp only at hδ
  rw [← hδ]
  exact h

theorem aux_sym_3074 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (htop : Top S a (algebraMap K F z) X) :
    AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X ∨ ∃ i, auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  by_cases hr : ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q)
  · right
    obtain ⟨q, hq⟩ := hr
    obtain ⟨-, hc⟩ := hC K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) h2 S.aux_sym_1668 hz' ha q
    obtain ⟨hx, hn, -⟩ := hc hq
    refine ⟨q.1, q.2, hq, ?_, ?_⟩
    · rw [← htop.2.1, hx]; rfl
    · have := htop.2.2.1
      rw [hn] at this
      exact this
  · left
    exact ⟨hr, htop.2.1, htop.2.2.1⟩

theorem eq_of_derivation_lem_699 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have aux_sym_8036 : (2 : F) ≠ 0 := by
    rw [h2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  apply aux_eq_lem_13371
  · exact (Valuation.ne_zero_iff _).mpr aux_sym_8036
  · exact (Valuation.ne_zero_iff _).mpr aux_sym_8036
  · exact S.size d 2
  · rw [S.aux_sym_4058, h2, S.const d 2]

theorem alg_hom_of_derivation_lem_16 (hC : Choice) (hT : auxDef_34) (hO : auxDef_9999) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (s : Bool) (d : S.Dir)
    (hr : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s))) :
    auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_38452 : S.w d 2 < 1 := by rw [eq_of_derivation_lem_699 S d]; exact h2
  have hex : ∃ q, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) q) := by
    by_contra hno
    have hout : AuxStruct21 D S.aux_sym_6643 S.δ0 a (algebraMap K F z) X := ⟨hno, htop.2.1, htop.2.2.1⟩
    exact (hO K F D S a z X hz ha htop hout d).1 ⟨(i, s), hr⟩
  obtain ⟨⟨j, t⟩, hj⟩ := hex
  obtain ⟨s', hs'⟩ := ((hT K F D S a z X hz ha).2 d).2.2 j ⟨t, hj⟩
  have hij : i = j :=
    ((hC K F D (S.w d) (S.δ d) a _ h_step_38452 (S.ap d) hζ ha (j, s')).2 hs').2.2 (i, s) hr
  subst hij
  obtain ⟨hx, hn, -⟩ := (hC K F D S.aux_sym_6643 S.δ0 a _ h2 S.aux_sym_1668 hζ ha (i, t)).2 hj
  refine ⟨t, hj, ?_, ?_⟩
  · exact hx.symm.trans htop.2.1
  · exact hn ▸ htop.2.2.1

theorem alg_hom_eq_of_derivation_lem_35 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (i : Fin 3) (d : S.Dir)
    (h : auxDef_71 D (S.w d) (S.δ d) (aux_sym_425 (algebraMap K F z) i a) X) :
    aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := by
  obtain ⟨s, hr, hz2, -⟩ := h
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h2 : algebraMap K F 2 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
    rwa [map_ofNat] at h2
  have aux_sym_5848 : S.w d 2 < 1 := by
    have e : S.w d 2 = S.aux_sym_6643 2 := by
      apply aux_eq_lem_13371 ((S.w d).ne_zero_iff.2 h_step_15702) (S.aux_sym_6643.ne_zero_iff.2 h_step_15702) (S.size d 2)
      rw [S.aux_sym_4058]
      have hc := S.const d 2
      rwa [map_ofNat] at hc
    rw [e]
    have hs := S.small
    simpa using hs
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hx := ((hC K F D (S.w d) (S.δ d) a (algebraMap K F z) aux_sym_5848 (S.ap d) hζ ha (i, s)).2 hr).1
  rw [hx]
  exact hz2

theorem aux_eq_lem_7744 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) :
    aux_sym_6360 (γ * η) = aux_sym_6360 γ + aux_sym_6360 η ∧ aux_sym_9748 (γ * η) = aux_sym_9748 γ + aux_sym_9748 η := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hη
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem aux_eq_lem_5753 {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) :
    aux_sym_6360 (γ ^ n) = n * aux_sym_6360 γ ∧ aux_sym_9748 (γ ^ n) = n * aux_sym_9748 γ := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
      toAdd_one, ofLex_zero, Prod.fst_zero, Prod.snd_zero, CharP.cast_eq_zero, zero_mul,
      neg_zero, and_self]
  | succ n ih =>
    rw [pow_succ, (aux_eq_lem_7744 (pow_ne_zero n hγ) hγ).1,
      (aux_eq_lem_7744 (pow_ne_zero n hγ) hγ).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aux_eq_lem_15588 {γ η : Γ} {len : ℝ} (h0 : γ = 0 ↔ η = 0) (ho : aux_sym_9748 η = -aux_sym_9748 γ)
    (hl : aux_sym_6360 η = aux_sym_6360 γ - len * aux_sym_9748 γ) (hγ : aux_sym_9748 γ = 0) : η = γ := by
  by_cases hz : γ = 0
  · rw [hz, ← h0.1 hz]
  · refine aux_eq_lem_13371 (fun h => hz (h0.2 h)) hz ?_ ?_
    · rw [hl, hγ]; simp
    · rw [ho, hγ]; simp

theorem aux_eq_lem_15090 {h_step_37974 h_step_44019 h_step_17050 h_step_25330 : Γ} {len : ℝ} {n : ℕ} (hn : 0 < n)
    (h1 : h_step_37974 = 0 ↔ h_step_17050 = 0) (h_step_6791 : aux_sym_9748 h_step_17050 = -aux_sym_9748 h_step_37974) (aux_sym_2961 : aux_sym_6360 h_step_17050 = aux_sym_6360 h_step_37974 - len * aux_sym_9748 h_step_37974)
    (h2 : h_step_44019 = 0 ↔ h_step_25330 = 0) (h_step_38745 : aux_sym_9748 h_step_25330 = -aux_sym_9748 h_step_44019) (aux_sym_7560 : aux_sym_6360 h_step_25330 = aux_sym_6360 h_step_44019 - len * aux_sym_9748 h_step_44019)
    (h : h_step_37974 = h_step_44019 ^ n) : h_step_17050 = h_step_25330 ^ n := by
  by_cases hz : h_step_44019 = 0
  · have e : h_step_37974 = 0 := by rw [h, hz, zero_pow hn.ne']
    rw [h1.1 e, h2.1 hz, zero_pow hn.ne']
  · have h_step_29774 : h_step_25330 ≠ 0 := fun e => hz (h2.2 e)
    have h_step_33313 : h_step_37974 ≠ 0 := by rw [h]; exact pow_ne_zero _ hz
    have h_step_21851 : h_step_17050 ≠ 0 := fun e => h_step_33313 (h1.2 e)
    obtain ⟨a1, a2⟩ := aux_eq_lem_5753 hz n
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_5753 h_step_29774 n
    refine aux_eq_lem_13371 h_step_21851 (pow_ne_zero _ h_step_29774) ?_ ?_
    · rw [aux_sym_2961, aux_sym_8407, aux_sym_7560, h, a1, a2]; push_cast; ring
    · rw [h_step_6791, aux_sym_6691, h_step_38745, h, a2]; ring

theorem mem_of_list_lem_2 {F : Type} [Field F] {L : List F} {g : F} {N : ℕ} (hN : 1 ≤ N)
    (hg : g ∈ L) : g ∈ auxDef_1897 N L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hg
  refine ⟨fun j => if j = n then 1 else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simp only [abs_one]; exact_mod_cast hN
    · simp
  · rw [Finset.prod_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem mem_of_list_lem_71 {F : Type} [Field F] {L : List F} {g : F} (hg : g ∈ auxDef_1897 20 L) :
    g ∈ auxDef_1897 200 L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by norm_num), rfl⟩

theorem mem_of_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    aux_sym_2142 D δ (aux_sym_425 ζ i a) ∈ aux_sym_1281 D δ a ζ := by
  unfold aux_sym_1281
  refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  refine List.mem_flatMap.2 ⟨0, List.mem_finRange 0, ?_⟩
  refine List.mem_append.2 (Or.inl ?_)
  simp [aux_sym_634]

theorem lt_of_derivation_lem_64 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have aux_sym_8036 : (2 : F) ≠ 0 := two_ne_zero
  have e : S.w d 2 = S.aux_sym_6643 2 := by
    refine aux_eq_lem_13371 ((Valuation.ne_zero_iff _).2 aux_sym_8036) ((Valuation.ne_zero_iff _).2 aux_sym_8036)
      (S.size d 2) ?_
    rw [S.aux_sym_4058 2, h2, S.const d 2]
  rw [e]
  simpa using S.small

theorem alg_hom_of_derivation_complex_lem (hC : Choice) (hE : auxDef_2509) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (X : Γ) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (htop : Top (C.S x') a (algebraMap K F z) X) (i : Fin 3)
    (h : aux_sym_142 D ((C.S x).w d) ((C.S x).δ d) (aux_sym_425 (algebraMap K F z) i a) X) :
    aux_sym_142 D ((C.S x').w d') ((C.S x').δ d') (aux_sym_425 (algebraMap K F z) i a) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, aux_sym_4717⟩ := C.edge _ _ he
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_9403 := htop.2.2.2 d'
  have hX : X ≠ 0 := htop.1.1
  have h_step_51372 : aux_sym_9748 X = 0 := htop.1.2.1
  have h_step_5882 := (C.S x').ap d'
  change (C.S x).δ d = (C.S x').δ d' at hδ
  rw [← hδ] at aux_sym_9403 h_step_5882 ⊢
  have hR : ∀ g ∈ aux_sym_10853 D ((C.S x).δ d) a (algebraMap K F z),
      ((C.S x).w d g = 0 ↔ (C.S x').w d' g = 0) ∧ aux_sym_9748 ((C.S x').w d' g) = -aux_sym_9748 ((C.S x).w d g) ∧
        aux_sym_6360 ((C.S x').w d' g) = aux_sym_6360 ((C.S x).w d g) - len * aux_sym_9748 ((C.S x).w d g) := by
    intro g hg
    have hm := aux_sym_4717 g hg
    exact ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hm.1, hm.2.1⟩
  have h_step_45233 := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z) hz' ha
    (fun g hg => (aux_sym_4717 g hg).2.2)
  have h_step_24630 := hC K F D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
    (lt_of_derivation_lem_64 (C.S x) d) ((C.S x).ap d) hz' ha
  have h_step_48651 := hC K F D ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (lt_of_derivation_lem_64 (C.S x') d') h_step_5882 hz' ha
  obtain ⟨⟨s, hr, hz2, -⟩, hnb⟩ := h
  have hr' : aux_sym_644 D ((C.S x').w d') ((C.S x).δ d) (aux_sym_78 a (algebraMap K F z) (i, s)) :=
    ((h_step_45233.2 (i, s)).1).1 hr
  obtain ⟨hx1, -⟩ := (h_step_24630 (i, s)).2 hr
  obtain ⟨h_step_7377, h_step_14462, -⟩ := (h_step_48651 (i, s)).2 hr'
  obtain ⟨g, hg, hxg, h_step_12197⟩ := h_step_45233.1 _ (Or.inl rfl)
  have hX2 : aux_sym_9748 (X ^ 2) = 0 := by rw [(aux_eq_lem_5753 hX 2).2, h_step_51372]; simp
  have h_step_17737 : (C.S x).w d g = X ^ 2 := by rw [← hxg, hx1]; exact hz2
  have h_step_51433 : (C.S x').w d' g = (C.S x).w d g :=
    aux_eq_lem_15588 (hR g hg).1 (hR g hg).2.1 (hR g hg).2.2 (by rw [h_step_17737]; exact hX2)
  refine ⟨⟨s, hr', ?_, ?_⟩, ?_⟩
  · change aux_sym_2658 D _ _ (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2
    rw [← h_step_7377, h_step_12197, h_step_51433, h_step_17737]
  · change auxDef_5415 D _ _ (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ _
    rw [← h_step_14462]
    exact aux_sym_9403
  · rcases hnb with hnb | hnb
    · left
      have hq := (h_step_45233.2 (i, false)).2.2
      have hs : aux_sym_78 a (algebraMap K F z) (i, false) = aux_sym_425 (algebraMap K F z) i a := by
        simp [aux_sym_78, aux_sym_389]
      rw [hs] at hq
      obtain ⟨g1, hg1, e1, h_step_44587⟩ := hq _ (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨g2, hg2, e2, h_step_21217⟩ := hq _ (Or.inr (Or.inl rfl))
      have h1 := hR g1 (mem_of_list_lem_71 hg1)
      have h2 := hR g2 (mem_of_list_lem_71 hg2)
      rw [h_step_44587, h_step_21217]
      exact aux_eq_lem_15090 (n := 8) (by norm_num) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
        (by rw [← e1, ← e2]; exact hnb)
    · right
      have hm : aux_sym_2142 D ((C.S x).δ d) (aux_sym_425 (algebraMap K F z) i a) ∈
          aux_sym_10853 D ((C.S x).δ d) a (algebraMap K F z) :=
        mem_of_list_lem_2 (by norm_num) (mem_of_derivation_lem_11 D _ a _ i)
      rw [aux_eq_lem_15588 (hR _ hm).1 (hR _ hm).2.1 (hR _ hm).2.2 (by rw [hnb]; exact h_step_51372)]
      exact hnb

theorem aux_eq_lem_15074 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold aux_sym_6360
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem aux_eq_lem_4156 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem aux_eq_zero_lem_961 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, aux_eq_lem_15074, aux_eq_lem_4156]
  exact ⟨rfl, neg_zero⟩

theorem aux_eq_lem_10135 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y ∧ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, aux_eq_lem_15074, aux_eq_lem_15074, aux_eq_lem_15074,
    aux_eq_lem_4156, aux_eq_lem_4156, aux_eq_lem_4156]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem aux_eq_lem_12751 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (x / y) = aux_sym_6360 x - aux_sym_6360 y ∧ aux_sym_9748 (x / y) = aux_sym_9748 x - aux_sym_9748 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div, aux_eq_lem_15074, aux_eq_lem_15074, aux_eq_lem_15074,
    aux_eq_lem_4156, aux_eq_lem_4156, aux_eq_lem_4156]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 - (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem aux_eq_lem_9680 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    aux_sym_6360 (x ^ n) = n * aux_sym_6360 x ∧ aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact aux_eq_zero_lem_961
  | succ n ih =>
    rw [pow_succ, (aux_eq_lem_10135 (pow_ne_zero _ hx) hx).1,
      (aux_eq_lem_10135 (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aux_le_lem_5533 {x y : Γ} (hx : x ≠ 0) (hxy : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr hx) hxy).ne'
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [aux_eq_lem_15074, aux_eq_lem_15074]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))

theorem eq_of_valuation_lem_411 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : v ζ = 1 := by
  have h_step_21241 : v ζ ^ 8 = 1 := by rw [← v.map_pow, hz, v.map_neg, v.map_one]
  have h0 : v ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at h_step_21241
    exact zero_ne_one h_step_21241
  have hp := aux_eq_lem_9680 h0 8
  rw [h_step_21241, aux_eq_zero_lem_961.1, aux_eq_zero_lem_961.2] at hp
  apply aux_eq_lem_13371 h0 one_ne_zero
  · rw [aux_eq_zero_lem_961.1]
    have := hp.1
    push_cast at this
    linarith
  · rw [aux_eq_zero_lem_961.2]
    have := hp.2
    push_cast at this
    omega

theorem aux_iff_lem_1466 {x y x' y' : Γ} (hx : aux_sym_6360 x = aux_sym_6360 x' ∧ (x = 0 ↔ x' = 0))
    (hy : aux_sym_6360 y = aux_sym_6360 y' ∧ (y = 0 ↔ y' = 0)) :
    aux_sym_6360 (max x y) = aux_sym_6360 (max x' y') ∧ (max x y = 0 ↔ max x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : max x y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left x y)).ne'
  have hm' : max x' y' ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h_step_51736) (le_max_left x' y')).ne'
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    exact hy.1
  · rw [max_eq_right h, max_eq_left h']
    have := aux_le_lem_5533 h0 h
    have := aux_le_lem_5533 h_step_48525 h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_right h']
    have := aux_le_lem_5533 h1 h
    have := aux_le_lem_5533 h_step_51736 h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_left h']
    exact hx.1

theorem aux_iff_lem_1949 {x y x' y' : Γ} (hx : aux_sym_6360 x = aux_sym_6360 x' ∧ (x = 0 ↔ x' = 0))
    (hy : aux_sym_6360 y = aux_sym_6360 y' ∧ (y = 0 ↔ y' = 0)) :
    aux_sym_6360 (min x y) = aux_sym_6360 (min x' y') ∧ (min x y = 0 ↔ min x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, min_eq_left zero_le, min_eq_left zero_le]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, min_eq_right zero_le, min_eq_right zero_le]
    exact ⟨rfl, Iff.rfl⟩
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : min x y ≠ 0 := by rcases min_choice x y with h | h <;> rw [h] <;> assumption
  have hm' : min x' y' ≠ 0 := by rcases min_choice x' y' with h | h <;> rw [h] <;> assumption
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    exact hx.1
  · rw [min_eq_left h, min_eq_right h']
    have := aux_le_lem_5533 h0 h
    have := aux_le_lem_5533 h_step_48525 h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_left h']
    have := aux_le_lem_5533 h1 h
    have := aux_le_lem_5533 h_step_51736 h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_right h']
    exact hy.1

theorem aux_iff_lem_2045 {x y x' y' : Γ} (hx : aux_sym_6360 x = aux_sym_6360 x' ∧ (x = 0 ↔ x' = 0))
    (hy : aux_sym_6360 y = aux_sym_6360 y' ∧ (y = 0 ↔ y' = 0)) :
    aux_sym_6360 (x * y) = aux_sym_6360 (x' * y') ∧ (x * y = 0 ↔ x' * y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_mul, zero_mul]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, mul_zero, mul_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero h_step_51736 h_step_48525)⟩
  rw [(aux_eq_lem_10135 h0 h1).1, (aux_eq_lem_10135 h_step_51736 h_step_48525).1, hx.1, hy.1]

theorem aux_iff_lem_1534 {x y x' y' : Γ} (hx : aux_sym_6360 x = aux_sym_6360 x' ∧ (x = 0 ↔ x' = 0))
    (hy : aux_sym_6360 y = aux_sym_6360 y' ∧ (y = 0 ↔ y' = 0)) :
    aux_sym_6360 (x / y) = aux_sym_6360 (x' / y') ∧ (x / y = 0 ↔ x' / y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_div, zero_div]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, div_zero, div_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h_step_51736 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_step_48525 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (div_ne_zero h0 h1) (div_ne_zero h_step_51736 h_step_48525)⟩
  rw [(aux_eq_lem_12751 h0 h1).1, (aux_eq_lem_12751 h_step_51736 h_step_48525).1, hx.1, hy.1]

theorem aux_iff_lem_1807 {x x' : Γ} (hx : aux_sym_6360 x = aux_sym_6360 x' ∧ (x = 0 ↔ x' = 0)) (n : ℕ) :
    aux_sym_6360 (x ^ n) = aux_sym_6360 (x' ^ n) ∧ (x ^ n = 0 ↔ x' ^ n = 0) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨rfl, Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact aux_iff_lem_2045 ih hx

theorem iff_of_finset_lem_34 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, aux_sym_6360 (f i) = aux_sym_6360 (f' i) ∧ (f i = 0 ↔ f' i = 0)) :
    aux_sym_6360 (s.sup f) = aux_sym_6360 (s.sup f') ∧ (s.sup f = 0 ↔ s.sup f' = 0) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨rfl, Iff.rfl⟩
  · intro i s _ ih
    rw [Finset.sup_insert, Finset.sup_insert]
    exact aux_iff_lem_1466 (h i) ih

theorem iff_of_valuation_lem_32 {F : Type} [Field F] (v v' : Valuation F Γ)
    (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = aux_sym_6360 (v' g)) (b : Fin 4 → F) :
    aux_sym_6360 (aux_sym_43 v b) = aux_sym_6360 (aux_sym_43 v' b) ∧ (aux_sym_43 v b = 0 ↔ aux_sym_43 v' b = 0) := by
  have hg : ∀ g, aux_sym_6360 (v g) = aux_sym_6360 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨aux_sym_6589 g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold aux_sym_43 aux_sym_4
  exact aux_iff_lem_1534 (aux_iff_lem_1949 (aux_iff_lem_1466 (hg _) (hg _))
    (aux_iff_lem_1466 (hg _) (hg _))) (iff_of_finset_lem_34 _ _ _ fun i => hg (b i))

theorem iff_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = aux_sym_6360 (v' g)) (b : Fin 4 → F) :
    aux_sym_6360 (aux_sym_2 D v b) = aux_sym_6360 (aux_sym_2 D v' b) ∧ (aux_sym_2 D v b = 0 ↔ aux_sym_2 D v' b = 0) := by
  have hg : ∀ g, aux_sym_6360 (v g) = aux_sym_6360 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨aux_sym_6589 g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold aux_sym_2 aux_sym_4
  exact aux_iff_lem_1534 (iff_of_finset_lem_34 _ _ _ fun q => hg _)
    (aux_iff_lem_1807 (iff_of_finset_lem_34 _ _ _ fun i => hg (b i)) 2)

theorem ne_zero_of_valuation_lem_40 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : aux_sym_4 v b ≠ 0 := by
  unfold aux_sym_4
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0)))
    (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ 0))).ne'

theorem ne_zero_of_valuation_lem_4 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : aux_sym_43 v b ≠ 0 := by
  unfold aux_sym_43
  refine div_ne_zero ?_ (ne_zero_of_valuation_lem_40 v b hb)
  rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h]
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0))) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 2))) (le_max_left _ _)).ne'

theorem ne_zero_of_valuation_derivation_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ha : aux_sym_5167.aux_sym_4461.aux_sym_9970 D a) : aux_sym_2 D v a ≠ 0 := by
  unfold aux_sym_2
  refine div_ne_zero ?_ (pow_ne_zero _ (ne_zero_of_valuation_lem_40 v a ha.ne))
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (ha.aux_sym_8187 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (0, 1)))).ne'

theorem eq_of_valuation_derivation_lem_168 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, v (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) : aux_sym_2 D v b = aux_sym_2 D v a := by
  have aux_sym_7039 : ∀ i j, v (aux_sym_68 D b i j) = v (aux_sym_68 D a (σ i) (σ j)) := by
    intro i j
    have h : aux_sym_68 D b i j = algebraMap K F (c i) * algebraMap K F (c j) * aux_sym_68 D a (σ i) (σ j) := by
      unfold aux_sym_68
      rw [hb i, hb j, Derivation.leibniz, Derivation.leibniz, D.map_algebraMap, D.map_algebraMap]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    rw [h, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hn : aux_sym_4 v b = aux_sym_4 v a := by
    unfold aux_sym_4
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      show v (b i) ≤ _
      rw [hb i, map_mul, hc, one_mul]
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro i _
      show v (a i) ≤ _
      have h1 : v (a i) = v (b (σ.symm i)) := by
        rw [hb, map_mul, hc, one_mul, Equiv.apply_symm_apply]
      rw [h1]
      exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ _)
  unfold aux_sym_2
  rw [hn]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    show v (aux_sym_68 D b q.1 q.2) ≤ _
    rw [aux_sym_7039]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le
    intro q _
    show v (aux_sym_68 D a q.1 q.2) ≤ _
    have h1 : v (aux_sym_68 D a q.1 q.2) = v (aux_sym_68 D b (σ.symm q.1) (σ.symm q.2)) := by
      rw [aux_sym_7039, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h1]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))

theorem alg_hom_eq_lem_331 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (i : Fin 3) : ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K),
      (∀ j, c j = 1 ∨ c j = z) ∧
        ∀ j, aux_sym_425 (algebraMap K F z) i a j = algebraMap K F (c j) * a (σ j) := by
  fin_cases i
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    simp [aux_sym_425]
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    fin_cases j <;> simp [aux_sym_425, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, z, 1, z], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp
    · fin_cases j <;> simp [aux_sym_425, Equiv.swap_apply_of_ne_of_ne]

theorem alg_hom_eq_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (i : Fin 3) : aux_sym_2 D v (aux_sym_425 (algebraMap K F z) i a) = aux_sym_2 D v a := by
  have aux_sym_6589 : v (algebraMap K F z) = 1 :=
    eq_of_valuation_lem_411 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, c, hc, hb⟩ := alg_hom_eq_lem_331 a z i
  refine eq_of_valuation_derivation_lem_168 D v a _ σ c (fun j => ?_) hb
  rcases hc j with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact aux_sym_6589

theorem alg_hom_ne_zero_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : ∀ j, a j ≠ 0) (i : Fin 3) :
    ∀ j, aux_sym_425 (algebraMap K F z) i a j ≠ 0 := by
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  obtain ⟨σ, c, hc, hb⟩ := alg_hom_eq_lem_331 a z i
  intro j
  rw [hb j]
  refine mul_ne_zero ?_ (ha _)
  rcases hc j with h | h <;> rw [h]
  · rw [map_one]
    exact one_ne_zero
  · exact (map_ne_zero (algebraMap K F)).mpr h_step_18726

theorem mem_of_list_lem_73 {F : Type} [Field F] (L : List F) {g : F} (h : g ∈ auxDef_1897 20 L) :
    g ∈ auxDef_1897 200 L := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, fun i => (he i).trans (by norm_num), rfl⟩

theorem eq_of_valuation_lem_352 {F : Type} [Field F] (v v' : Valuation F Γ) (T : Set F) (len : ℝ)
    (hT : ∀ g ∈ T, aux_sym_6360 (v' g) = aux_sym_6360 (v g) - len * aux_sym_9748 (v g))
    (f : Valuation F Γ → Γ) (hf : ∃ g ∈ T, f v = v g ∧ f v' = v' g) :
    aux_sym_6360 (f v') = aux_sym_6360 (f v) - len * aux_sym_9748 (f v) := by
  obtain ⟨g, hg, h1, h2⟩ := hf
  rw [h1, h2]
  exact hT g hg

theorem alg_hom_lt_of_derivation_complex_lem_2 (hE : auxDef_2509) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ ∀ i : Fin 3,
      aux_sym_6360 (aux_sym_43 (C.S x').aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a) * aux_sym_2 D (C.S x').aux_sym_6643 a) =
        aux_sym_6360 (aux_sym_43 (C.S x).aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a) * aux_sym_2 D (C.S x).aux_sym_6643 a) -
          len * aux_sym_9748 (aux_sym_43 ((C.S x).w d) (aux_sym_425 (algebraMap K F z) i a) * aux_sym_2 D ((C.S x).w d) a) ∧
      aux_sym_6360 (auxDef_189 D (C.S x').aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a)) =
        aux_sym_6360 (auxDef_189 D (C.S x).aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a)) -
          len * aux_sym_9748 (auxDef_189 D ((C.S x).w d) (aux_sym_425 (algebraMap K F z) i a)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨-, len, hlen, h_step_5968⟩ := C.edge _ _ he
  have hT : ∀ g ∈ aux_sym_5167.aux_sym_4461.aux_sym_10853 D ((C.S x).δ d) a (algebraMap K F z),
      aux_sym_9748 ((C.S x').w d' g) = -aux_sym_9748 ((C.S x).w d g) ∧
        aux_sym_6360 ((C.S x').w d' g) = aux_sym_6360 ((C.S x).w d g) - len * aux_sym_9748 ((C.S x).w d g) ∧
        ((C.S x).w d g ≤ 1 ↔ (C.S x').w d' g ≤ 1) := h_step_5968
  obtain ⟨aux_sym_4735, aux_sym_2947⟩ := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg => (hT g hg).2.2)
  have hT' : ∀ g ∈ aux_sym_5167.aux_sym_4461.aux_sym_10853 D ((C.S x).δ d) a (algebraMap K F z),
      aux_sym_6360 ((C.S x').w d' g) = aux_sym_6360 ((C.S x).w d g) - len * aux_sym_9748 ((C.S x).w d g) :=
    fun g hg => (hT g hg).2.1
  have hep := eq_of_valuation_lem_352 _ _ _ len hT' (fun v => aux_sym_2 D v a)
    (aux_sym_4735 _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨len, hlen, fun i => ?_⟩
  obtain ⟨-, -, hq⟩ := aux_sym_2947 (i, false)
  obtain ⟨g, hg, h1, h2⟩ := hq _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have aux_sym_9897 := eq_of_valuation_lem_352 _ _ _ len hT' (fun v => aux_sym_43 v (aux_sym_425 (algebraMap K F z) i a))
    ⟨g, mem_of_list_lem_73 _ hg, h1, h2⟩
  have hb := alg_hom_ne_zero_lem_15 a z hz ha.ne i
  have hs0 : ∀ v : Valuation F Γ, aux_sym_43 v (aux_sym_425 (algebraMap K F z) i a) ≠ 0 :=
    fun v => ne_zero_of_valuation_lem_4 v _ hb
  have he0 : ∀ v : Valuation F Γ, aux_sym_2 D v a ≠ 0 := fun v => ne_zero_of_valuation_derivation_lem_30 D v a ha
  have aux_sym_2965 : ∀ (y : C.V) (e : (C.S y).Dir),
      aux_sym_6360 (aux_sym_43 (C.S y).aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a)) =
               aux_sym_6360 (aux_sym_43 ((C.S y).w e) (aux_sym_425 (algebraMap K F z) i a)) ∧
        aux_sym_6360 (aux_sym_2 D (C.S y).aux_sym_6643 a) = aux_sym_6360 (aux_sym_2 D ((C.S y).w e) a) := fun y e =>
    ⟨(iff_of_valuation_lem_32 _ _ (fun g => ((C.S y).size e g).symm) _).1,
      (iff_of_valuation_derivation_lem_3 D _ _ (fun g => ((C.S y).size e g).symm) a).1⟩
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_2965 x d
  obtain ⟨aux_sym_3657, aux_sym_9236⟩ := aux_sym_2965 x' d'
  unfold auxDef_189
  rw [alg_hom_eq_of_valuation_derivation_lem_3 D _ a z hz i, alg_hom_eq_of_valuation_derivation_lem_3 D _ a z hz i,
    alg_hom_eq_of_valuation_derivation_lem_3 D _ a z hz i]
  rw [(aux_eq_lem_10135 (hs0 _) (he0 _)).1, (aux_eq_lem_10135 (hs0 _) (he0 _)).1,
    (aux_eq_lem_10135 (hs0 _) (he0 _)).2, (aux_eq_lem_12751 (he0 _) (hs0 _)).1,
    (aux_eq_lem_12751 (he0 _) (hs0 _)).1, (aux_eq_lem_12751 (he0 _) (hs0 _)).2]
  push_cast
  constructor
  · rw [mul_add]
    linarith
  · rw [mul_sub]
    linarith

theorem aux_eq_zero_lem_1947 : aux_sym_9748 (0 : Γ) = 0 := by
  unfold aux_sym_9748
  simp

theorem aux_eq_lem_16555 (x : Γ) : aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  by_cases hx : x = 0
  · subst hx
    simp [aux_eq_zero_lem_1947]
  · obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← WithZero.coe_inv]
    unfold aux_sym_9748
    rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
    simp only [WithZero.unzero_coe, toAdd_inv]
    rfl

theorem aux_sym_8518 (x y : Γ) : aux_sym_9748 (x * y) = 0 ∨ aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  by_cases hx : x = 0
  · left
    subst hx
    simp [aux_eq_zero_lem_1947]
  by_cases hy : y = 0
  · left
    subst hy
    simp [aux_eq_zero_lem_1947]
  right
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd g)).2 + (ofLex (Multiplicative.toAdd h)).2) = _
  ring

theorem aux_sym_4758 (x y : Γ) : aux_sym_9748 (x / y) = 0 ∨ aux_sym_9748 (x / y) = aux_sym_9748 x - aux_sym_9748 y := by
  rw [div_eq_mul_inv]
  rcases aux_sym_8518 x y⁻¹ with h | h
  · exact Or.inl h
  · right
    rw [h, aux_eq_lem_16555]
    ring

theorem aux_sym_6510 (x y : Γ) : aux_sym_9748 (max x y) = aux_sym_9748 x ∨ aux_sym_9748 (max x y) = aux_sym_9748 y := by
  rcases max_choice x y with h | h <;> simp [h]

theorem aux_sym_5692 (x y : Γ) : aux_sym_9748 (min x y) = aux_sym_9748 x ∨ aux_sym_9748 (min x y) = aux_sym_9748 y := by
  rcases min_choice x y with h | h <;> simp [h]

theorem finset_eq_zero_lem_18 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Γ)
    (h : ∀ i, aux_sym_9748 (f i) = 0) : aux_sym_9748 (Finset.univ.sup f) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]
  exact h i

theorem eq_of_valuation_lem_280 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h_step_21241 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ (zero_le : (0 : Γ) ≤ w ζ) h1 (n := 8) (by norm_num)
    rw [h_step_21241] at this
    exact absurd this (lt_irrefl 1)
  · exact h1
  · have := one_lt_pow₀ h1 (n := 8) (by norm_num)
    rw [h_step_21241] at this
    exact absurd this (lt_irrefl 1)

theorem aux_eq_lem_12029 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F), (∀ j, aux_sym_425 ζ i a j = c j * a (σ j)) ∧
      ∀ j, c j = 1 ∨ c j = ζ := by
  fin_cases i
  · exact ⟨Equiv.refl _, fun _ => 1, fun j => by simp [aux_sym_425], fun _ => Or.inl rfl⟩
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun j => ?_, fun _ => Or.inl rfl⟩
    fin_cases j <;> simp [aux_sym_425, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, ζ, 1, ζ], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp [aux_sym_425, Equiv.swap_apply_of_ne_of_ne]
    · fin_cases j <;> simp

theorem eq_of_valuation_derivation_lem_278 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F)
    (hb : ∀ j, b j = c j * a (σ j)) (hc : ∀ j, w (c j) = 1 ∧ D (c j) = 0) :
    aux_sym_4 w b = aux_sym_4 w a ∧ aux_sym_2 D w b = aux_sym_2 D w a := by
  have hw : ∀ j, w (b j) = w (a (σ j)) := fun j => by rw [hb, map_mul, (hc j).1, one_mul]
  have aux_sym_7039 : ∀ p q, w (aux_sym_68 D b p q) = w (aux_sym_68 D a (σ p) (σ q)) := by
    intro p q
    have : aux_sym_68 D b p q = c p * c q * aux_sym_68 D a (σ p) (σ q) := by
      simp only [aux_sym_68, hb, Derivation.leibniz, (hc p).2, (hc q).2, smul_eq_mul]
      ring
    rw [this, map_mul, map_mul, (hc p).1, (hc q).1, one_mul, one_mul]
  have hn : aux_sym_4 w b = aux_sym_4 w a := by
    unfold aux_sym_4
    apply le_antisymm
    · exact Finset.sup_le fun j _ => (hw j).symm ▸
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ j))
    · refine Finset.sup_le fun j _ => ?_
      have := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ (σ.symm j))
      simpa [hw] using this
  refine ⟨hn, ?_⟩
  unfold aux_sym_2
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (aux_sym_7039 q.1 q.2).symm ▸
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))
    simpa [aux_sym_7039] using this

theorem eq_of_valuation_derivation_lem_317 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : aux_sym_43 w b = min (aux_sym w b) (aux_sym w (aux_sym_648 b)) := by
  have hn : aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b :=
    (eq_of_valuation_derivation_lem_278 D w b (aux_sym_648 b) ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (fun _ => 1)
      (fun j => by fin_cases j <;> simp [aux_sym_648, Equiv.swap_apply_of_ne_of_ne])
      (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)).1
  have hmono : Monotone fun x : Γ => x / aux_sym_4 w b := fun x y hxy => by
    simp only [div_eq_mul_inv]
    rw [mul_comm x, mul_comm y]
    exact mul_le_mul_right hxy _
  unfold aux_sym_43 aux_sym
  rw [hn]
  simpa [aux_sym_648] using hmono.map_min

theorem alg_hom_le_of_derivation_lem_6 (hF : auxDef_11888) (hN : auxDef_12683) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (B : Set F) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (hm : auxDef_1794 K a)
    (hb : aux_sym_363 D a ⊆ B) (d : S.Dir)
    (hd : S.aux_sym_311 B d ∨ ∃ n : ℤ, 0 ≤ n ∧ S.AuxNs329 (aux_sym_10853 D (S.δ d) a (algebraMap K F z)) n d) (i : Fin 3) :
    0 ≤ aux_sym_9748 (aux_sym_43 (S.w d) (aux_sym_425 (algebraMap K F z) i a) * aux_sym_2 D (S.w d) a) ∧
      0 ≤ aux_sym_9748 (auxDef_189 D (S.w d) (aux_sym_425 (algebraMap K F z) i a)) := by
  have h_step_18011 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := eq_of_valuation_lem_280 _ _ h_step_18011
  have h_step_19052 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  obtain ⟨σ, c, aux_sym_9871, hc⟩ := aux_eq_lem_12029 (algebraMap K F z) a i
  have hc' : ∀ j, S.w d (c j) = 1 ∧ D (c j) = 0 := fun j => by
    rcases hc j with h | h <;> rw [h]
    · exact ⟨map_one _, D.map_one_eq_zero⟩
    · exact ⟨hζ, h_step_19052⟩
  have h_step_3546 := eq_of_valuation_derivation_lem_278 D (S.w d) a _ σ c aux_sym_9871 hc'
  have key : aux_sym_9748 (aux_sym_43 (S.w d) (aux_sym_425 (algebraMap K F z) i a)) = 0 ∧ 0 ≤ aux_sym_9748 (aux_sym_2 D (S.w d) a) := by
    rcases hd with h_step_31574 | ⟨n, hn, aux_sym_9899⟩
    · have h := (hF K F D S a z 1 hz ha d B hb h_step_31574).2.2
      have haj : ∀ j, aux_sym_9748 (S.w d (a j)) = 0 := fun j => h _ ⟨j, j, Or.inl rfl⟩
      have h_step_17731 : ∀ j, aux_sym_9748 (S.w d (aux_sym_425 (algebraMap K F z) i a j)) = 0 := fun j => by
        rw [aux_sym_9871 j, map_mul, (hc' j).1, one_mul]
        exact haj _
      have hnA : aux_sym_9748 (aux_sym_4 (S.w d) a) = 0 := finset_eq_zero_lem_18 _ haj
      have h_step_41031 : aux_sym_9748 (aux_sym_4 (S.w d) a ^ 2) = 0 := by
        rw [pow_two]
        rcases aux_sym_8518 (aux_sym_4 (S.w d) a) (aux_sym_4 (S.w d) a) with h1 | h1 <;> omega
      constructor
      · unfold aux_sym_43
        rw [h_step_3546.1]
        have hm : aux_sym_9748 (min (max (S.w d (aux_sym_425 (algebraMap K F z) i a 0))
            (S.w d (aux_sym_425 (algebraMap K F z) i a 1))) (max (S.w d (aux_sym_425 (algebraMap K F z) i a 2))
            (S.w d (aux_sym_425 (algebraMap K F z) i a 3)))) = 0 := by
          rcases aux_sym_5692 (max (S.w d (aux_sym_425 (algebraMap K F z) i a 0))
            (S.w d (aux_sym_425 (algebraMap K F z) i a 1))) (max (S.w d (aux_sym_425 (algebraMap K F z) i a 2))
            (S.w d (aux_sym_425 (algebraMap K F z) i a 3))) with h1 | h1 <;> rw [h1]
          · rcases aux_sym_6510 (S.w d (aux_sym_425 (algebraMap K F z) i a 0))
              (S.w d (aux_sym_425 (algebraMap K F z) i a 1)) with h2 | h2 <;> rw [h2] <;> exact h_step_17731 _
          · rcases aux_sym_6510 (S.w d (aux_sym_425 (algebraMap K F z) i a 2))
              (S.w d (aux_sym_425 (algebraMap K F z) i a 3)) with h2 | h2 <;> rw [h2] <;> exact h_step_17731 _
        rcases aux_sym_4758 _ (aux_sym_4 (S.w d) a) with h1 | h1 <;> omega
      · unfold aux_sym_2
        have hs : aux_sym_9748 (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2)) = 0 :=
          finset_eq_zero_lem_18 _ fun q => h _ ⟨q.1, q.2, Or.inr (Or.inr (Or.inr rfl))⟩
        rcases aux_sym_4758
          (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2))
          (aux_sym_4 (S.w d) a ^ 2) with h1 | h1 <;> omega
    · have h := hN K F D S a z 1 hz ha hm d n hn aux_sym_9899
      have h0 := (h.2.2.2 (i, false)).1
      have h1 := (h.2.2.2 (i, true)).1
      simp only [aux_sym_78, aux_sym_389] at h0 h1
      refine ⟨?_, h.2.2.1⟩
      rw [eq_of_valuation_derivation_lem_317 D]
      rcases aux_sym_5692 (aux_sym (S.w d) (aux_sym_425 (algebraMap K F z) i a))
        (aux_sym (S.w d) (aux_sym_648 (aux_sym_425 (algebraMap K F z) i a))) with h2 | h2 <;> rw [h2]
      · exact h0
      · exact h1
  obtain ⟨hs, he⟩ := key
  unfold auxDef_189
  rw [h_step_3546.2]
  constructor
  · rcases aux_sym_8518 (aux_sym_43 (S.w d) (aux_sym_425 (algebraMap K F z) i a)) (aux_sym_2 D (S.w d) a)
      with h | h <;> omega
  · rcases aux_sym_4758 (aux_sym_2 D (S.w d) a) (aux_sym_43 (S.w d) (aux_sym_425 (algebraMap K F z) i a))
      with h | h <;> omega

theorem aux_eq_lem_12630 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 ∧
      aux_sym_9748 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  unfold aux_sym_6360 aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp

theorem aux_eq_lem_11473 {γ : Γ} (h : γ ≠ 0) :
    ∃ m : Multiplicative (ℝ ×ₗ ℤ), (m : Γ) = γ :=
  ⟨_, WithZero.coe_unzero h⟩

theorem aux_ne_zero_lem_1092 {γ γ' : Γ} (h : γ ≠ 0) (hle : γ ≤ γ') : γ' ≠ 0 := by
  rintro rfl
  exact h (le_antisymm hle zero_le)

theorem aux_sym_10694 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ aux_sym_6360 γ < aux_sym_6360 γ' ∨ aux_sym_6360 γ = aux_sym_6360 γ' ∧ aux_sym_9748 γ' ≤ aux_sym_9748 γ := by
  obtain ⟨m, rfl⟩ := aux_eq_lem_11473 h
  obtain ⟨m', rfl⟩ := aux_eq_lem_11473 h'
  rw [(aux_eq_lem_12630 m).1, (aux_eq_lem_12630 m').1, (aux_eq_lem_12630 m).2,
    (aux_eq_lem_12630 m').2, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem aux_le_lem_8976 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    aux_sym_6360 γ ≤ aux_sym_6360 γ' := by
  rcases (aux_sym_10694 h h').1 hle with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

theorem aux_eq_lem_15069 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (γ * γ') = aux_sym_6360 γ + aux_sym_6360 γ' ∧ aux_sym_9748 (γ * γ') = aux_sym_9748 γ + aux_sym_9748 γ' := by
  obtain ⟨m, rfl⟩ := aux_eq_lem_11473 h
  obtain ⟨m', rfl⟩ := aux_eq_lem_11473 h'
  rw [← WithZero.coe_mul, (aux_eq_lem_12630 _).1, (aux_eq_lem_12630 _).2,
    (aux_eq_lem_12630 m).1, (aux_eq_lem_12630 m).2, (aux_eq_lem_12630 m').1,
    (aux_eq_lem_12630 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 + (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem aux_eq_lem_14932 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_6360 (γ / γ') = aux_sym_6360 γ - aux_sym_6360 γ' ∧ aux_sym_9748 (γ / γ') = aux_sym_9748 γ - aux_sym_9748 γ' := by
  obtain ⟨m, rfl⟩ := aux_eq_lem_11473 h
  obtain ⟨m', rfl⟩ := aux_eq_lem_11473 h'
  rw [← WithZero.coe_div, (aux_eq_lem_12630 _).1, (aux_eq_lem_12630 _).2,
    (aux_eq_lem_12630 m).1, (aux_eq_lem_12630 m).2, (aux_eq_lem_12630 m').1,
    (aux_eq_lem_12630 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 - (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem aux_eq_lem_5338 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (max x y) = max (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (aux_le_lem_8976 hx hy h)]
  · rw [max_eq_left h, max_eq_left (aux_le_lem_8976 hy hx h)]

theorem aux_eq_lem_5232 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_6360 (min x y) = min (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (aux_le_lem_8976 hx hy h)]
  · rw [min_eq_right h, min_eq_right (aux_le_lem_8976 hy hx h)]

theorem aux_ne_zero_lem_1070 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ aux_sym_6360 y = aux_sym_6360 y') :
    max x y ≠ 0 ∧ max x' y' ≠ 0 ∧ aux_sym_6360 (max x y) = aux_sym_6360 (max x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, aux_sym_10106⟩ := hy
  refine ⟨aux_ne_zero_lem_1092 h1 (le_max_left _ _), aux_ne_zero_lem_1092 h2 (le_max_left _ _), ?_⟩
  rw [aux_eq_lem_5338 h1 h4, aux_eq_lem_5338 h2 h5, h3, aux_sym_10106]

theorem aux_ne_zero_lem_293 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ aux_sym_6360 y = aux_sym_6360 y') :
    min x y ≠ 0 ∧ min x' y' ≠ 0 ∧ aux_sym_6360 (min x y) = aux_sym_6360 (min x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, aux_sym_10106⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [aux_eq_lem_5232 h1 h4, aux_eq_lem_5232 h2 h5, h3, aux_sym_10106]

theorem aux_ne_zero_lem_944 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ aux_sym_6360 x = aux_sym_6360 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ aux_sym_6360 y = aux_sym_6360 y') :
    x / y ≠ 0 ∧ x' / y' ≠ 0 ∧ aux_sym_6360 (x / y) = aux_sym_6360 (x' / y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, aux_sym_10106⟩ := hy
  refine ⟨div_ne_zero h1 h4, div_ne_zero h2 h5, ?_⟩
  rw [(aux_eq_lem_14932 h1 h4).1, (aux_eq_lem_14932 h2 h5).1, h3, aux_sym_10106]

theorem aux_ne_zero_lem_947 {x x' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ aux_sym_6360 x = aux_sym_6360 x') :
    x ^ 2 ≠ 0 ∧ x' ^ 2 ≠ 0 ∧ aux_sym_6360 (x ^ 2) = aux_sym_6360 (x' ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨pow_ne_zero _ h1, pow_ne_zero _ h2, ?_⟩
  rw [pow_two, pow_two, (aux_eq_lem_15069 h1 h1).1, (aux_eq_lem_15069 h2 h2).1, h3]

theorem ne_zero_of_valuation_finset_lem_2 {F ι : Type} [Field F] (s : Finset ι) (u v : Valuation F Γ)
    (f : ι → F) (hs : ∀ g, aux_sym_6360 (u g) = aux_sym_6360 (v g)) (q0 : ι) (h0 : q0 ∈ s) (aux_sym_2439 : f q0 ≠ 0) :
    (s.sup fun q => u (f q)) ≠ 0 ∧ (s.sup fun q => v (f q)) ≠ 0 ∧
      aux_sym_6360 (s.sup fun q => u (f q)) = aux_sym_6360 (s.sup fun q => v (f q)) := by
  have aux_sym_8036 : s.Nonempty := ⟨q0, h0⟩
  obtain ⟨aux_sym_1323, aux_sym_1386, e1⟩ := Finset.exists_mem_eq_sup s aux_sym_8036 fun q => u (f q)
  obtain ⟨aux_sym_1492, aux_sym_5010, e2⟩ := Finset.exists_mem_eq_sup s aux_sym_8036 fun q => v (f q)
  have a1 : v (f aux_sym_1323) ≤ v (f aux_sym_1492) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) aux_sym_1386
  have a2 : u (f aux_sym_1492) ≤ u (f aux_sym_1323) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) aux_sym_5010
  have a3 : u (f q0) ≤ u (f aux_sym_1323) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) h0
  have aux_sym_6438 : v (f q0) ≤ v (f aux_sym_1492) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) h0
  have n1 : u (f aux_sym_1323) ≠ 0 := aux_ne_zero_lem_1092 ((u.ne_zero_iff).2 aux_sym_2439) a3
  have aux_sym_6544 : v (f aux_sym_1492) ≠ 0 := aux_ne_zero_lem_1092 ((v.ne_zero_iff).2 aux_sym_2439) aux_sym_6438
  have h_step_19918 : v (f aux_sym_1323) ≠ 0 := (v.ne_zero_iff).2 ((u.ne_zero_iff).1 n1)
  have h_step_44002 : u (f aux_sym_1492) ≠ 0 := (u.ne_zero_iff).2 ((v.ne_zero_iff).1 aux_sym_6544)
  rw [e1, e2]
  refine ⟨n1, aux_sym_6544, le_antisymm ?_ ?_⟩
  · rw [hs]; exact aux_le_lem_8976 h_step_19918 aux_sym_6544 a1
  · rw [← hs]; exact aux_le_lem_8976 h_step_44002 n1 a2

theorem eq_zero_of_valuation_finset_lem {F ι : Type} [Field F] (s : Finset ι) (v : Valuation F Γ)
    (f : ι → F) (aux_sym_6589 : ∀ g, aux_sym_9748 (v g) = 0) (aux_sym_8036 : s.Nonempty) :
    aux_sym_9748 (s.sup fun q => v (f q)) = 0 := by
  obtain ⟨aux_sym_1323, -, e1⟩ := Finset.exists_mem_eq_sup s aux_sym_8036 fun q => v (f q)
  rw [e1]
  exact aux_sym_6589 _

theorem aux_eq_zero_lem_1724 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) :
    aux_sym_9748 (max x y) = 0 ∧ aux_sym_9748 (min x y) = 0 := by
  constructor
  · rcases max_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption

theorem aux_ne_zero_lem_345 {x y : Γ} (hx : x ≠ 0 ∧ aux_sym_9748 x = 0) (hy : y ≠ 0 ∧ aux_sym_9748 y = 0) :
    x / y ≠ 0 ∧ aux_sym_9748 (x / y) = 0 := by
  refine ⟨div_ne_zero hx.1 hy.1, ?_⟩
  rw [(aux_eq_lem_14932 hx.1 hy.1).2, hx.2, hy.2, sub_zero]

theorem aux_ne_zero_lem_305 {x : Γ} (hx : x ≠ 0 ∧ aux_sym_9748 x = 0) : x ^ 2 ≠ 0 ∧ aux_sym_9748 (x ^ 2) = 0 := by
  refine ⟨pow_ne_zero _ hx.1, ?_⟩
  rw [pow_two, (aux_eq_lem_15069 hx.1 hx.1).2, hx.2, add_zero]

theorem ne_zero_of_valuation_derivation_lem_37 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u v : Valuation F Γ) (b : Fin 4 → F)
    (hs : ∀ g, aux_sym_6360 (u g) = aux_sym_6360 (v g)) (hb : ∀ k, b k ≠ 0) (hp : aux_sym_68 D b 0 1 ≠ 0) :
    auxDef_189 D u b ≠ 0 ∧ auxDef_189 D v b ≠ 0 ∧ aux_sym_6360 (auxDef_189 D u b) = aux_sym_6360 (auxDef_189 D v b) := by
  have base : ∀ k, u (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ aux_sym_6360 (u (b k)) = aux_sym_6360 (v (b k)) :=
    fun k => ⟨(u.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), hs _⟩
  have hA : (Finset.univ.sup fun k : Fin 4 => u (b k)) ≠ 0 ∧
      (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      aux_sym_6360 (Finset.univ.sup fun k : Fin 4 => u (b k)) =
        aux_sym_6360 (Finset.univ.sup fun k : Fin 4 => v (b k)) :=
    ne_zero_of_valuation_finset_lem_2 Finset.univ u v b hs 0 (Finset.mem_univ _) (hb 0)
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (aux_sym_68 D b q.1 q.2)) ≠ 0 ∧
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D b q.1 q.2)) ≠ 0 ∧
      aux_sym_6360 (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (aux_sym_68 D b q.1 q.2)) =
        aux_sym_6360 (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D b q.1 q.2)) :=
    ne_zero_of_valuation_finset_lem_2 Finset.univ u v (fun q : Fin 4 × Fin 4 => aux_sym_68 D b q.1 q.2) hs (0, 1)
      (Finset.mem_univ _) hp
  have hM := aux_ne_zero_lem_293 (aux_ne_zero_lem_1070 (base 0) (base 1))
    (aux_ne_zero_lem_1070 (base 2) (base 3))
  exact aux_ne_zero_lem_944 (aux_ne_zero_lem_944 hS (aux_ne_zero_lem_947 hA))
    (aux_ne_zero_lem_944 hM hA)

theorem eq_zero_of_valuation_derivation_lem_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (aux_sym_6589 : ∀ g, aux_sym_9748 (v g) = 0)
    (hb : ∀ k, b k ≠ 0) (hp : aux_sym_68 D b 0 1 ≠ 0) : aux_sym_9748 (auxDef_189 D v b) = 0 := by
  have hA : (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      aux_sym_9748 (Finset.univ.sup fun k : Fin 4 => v (b k)) = 0 :=
    ⟨(ne_zero_of_valuation_finset_lem_2 Finset.univ v v b (fun _ => rfl) 0 (Finset.mem_univ _) (hb 0)).1,
      eq_zero_of_valuation_finset_lem Finset.univ v b aux_sym_6589 Finset.univ_nonempty⟩
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D b q.1 q.2)) ≠ 0 ∧
      aux_sym_9748 (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D b q.1 q.2)) = 0 :=
    ⟨(ne_zero_of_valuation_finset_lem_2 Finset.univ v v (fun q : Fin 4 × Fin 4 => aux_sym_68 D b q.1 q.2)
        (fun _ => rfl) (0, 1) (Finset.mem_univ _) hp).1,
      eq_zero_of_valuation_finset_lem Finset.univ v (fun q : Fin 4 × Fin 4 => aux_sym_68 D b q.1 q.2) aux_sym_6589
        Finset.univ_nonempty⟩
  have base : ∀ k, v (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ aux_sym_6360 (v (b k)) = aux_sym_6360 (v (b k)) :=
    fun k => ⟨(v.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), rfl⟩
  have hM : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 ∧
      aux_sym_9748 (min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3)))) = 0 :=
    ⟨(aux_ne_zero_lem_293 (aux_ne_zero_lem_1070 (base 0) (base 1))
        (aux_ne_zero_lem_1070 (base 2) (base 3))).1,
      (aux_eq_zero_lem_1724 (aux_eq_zero_lem_1724 (aux_sym_6589 (b 0)) (aux_sym_6589 (b 1))).1
        (aux_eq_zero_lem_1724 (aux_sym_6589 (b 2)) (aux_sym_6589 (b 3))).1).2⟩
  exact (aux_ne_zero_lem_345 (aux_ne_zero_lem_345 hS (aux_ne_zero_lem_305 hA))
    (aux_ne_zero_lem_345 hM hA)).2

theorem of_derivation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : aux_sym_9970 D a) :
    aux_sym_9970 D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨heq, aux_sym_8036, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, h_step_27897⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a 0 ^ 8 + a 3 ^ 8 = a 2 ^ 8 + a 1 ^ 8
    linear_combination heq
  · intro k
    fin_cases k
    exacts [aux_sym_8036 0, aux_sym_8036 2, aux_sym_8036 1, aux_sym_8036 3]
  · exact ⟨aux_sym_6212, aux_sym_9003, aux_sym_2337⟩
  · intro r s hrs
    have hσ : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
    have e : aux_sym_68 D ![a 0, a 2, a 1, a 3] r s =
        aux_sym_68 D a ((![0, 2, 1, 3] : Fin 4 → Fin 4) r) ((![0, 2, 1, 3] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> rfl
    rw [e]
    exact h_step_27897 _ _ (hσ.ne hrs)

theorem of_derivation_lem_85 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : aux_sym_9970 D a) (ζ : F) (hζ : ζ ^ 8 = -1)
    (h_step_19052 : D ζ = 0) : aux_sym_9970 D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨heq, aux_sym_8036, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, h_step_27897⟩ := ha
  have aux_sym_4691 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 = (ζ * a 3) ^ 8 + a 2 ^ 8
    linear_combination heq + (a 1 ^ 8 - a 3 ^ 8) * hζ
  · intro k
    fin_cases k
    exacts [aux_sym_8036 0, mul_ne_zero aux_sym_4691 (aux_sym_8036 3), aux_sym_8036 2, mul_ne_zero aux_sym_4691 (aux_sym_8036 1)]
  · show a 0 ^ 8 ≠ (ζ * a 3) ^ 8
    intro h
    apply aux_sym_2337
    linear_combination h + a 3 ^ 8 * hζ
  · exact aux_sym_6212
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 ≠ 0
    intro h
    apply aux_sym_9003
    linear_combination h - a 1 ^ 8 * hζ
  · intro r s hrs
    have hσ : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide
    have hc : ∀ r, (![1, ζ, 1, ζ] : Fin 4 → F) r ≠ 0 := by
      intro r
      fin_cases r
      exacts [one_ne_zero, aux_sym_4691, one_ne_zero, aux_sym_4691]
    have e : aux_sym_68 D ![a 0, ζ * a 3, a 2, ζ * a 1] r s =
        (![1, ζ, 1, ζ] : Fin 4 → F) r * (![1, ζ, 1, ζ] : Fin 4 → F) s *
          aux_sym_68 D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) r) ((![0, 3, 2, 1] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> simp [aux_sym_68, Derivation.leibniz, h_step_19052] <;> ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hc r) (hc s)) (h_step_27897 _ _ (hσ.ne hrs))

theorem alg_hom_of_derivation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a)
    (i : Fin 3) : aux_sym_9970 D (aux_sym_425 (algebraMap K F z) i a) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  fin_cases i
  · exact ha
  · exact of_derivation_lem_26 D a ha
  · exact of_derivation_lem_85 D a ha _ hζ (D.map_algebraMap z)

theorem alg_hom_ne_zero_of_derivation_lem (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (i : Fin 3) :
    aux_sym_9970 D (aux_sym_425 (algebraMap K F z) i a) ∧ auxDef_189 D S.aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a) ≠ 0 ∧
      aux_sym_9748 (auxDef_189 D S.aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a)) = 0 ∧
      ∀ d, 0 ≤ aux_sym_9748 (auxDef_189 D (S.w d) (aux_sym_425 (algebraMap K F z) i a)) →
        auxDef_189 D (S.w d) (aux_sym_425 (algebraMap K F z) i a) ≤ auxDef_189 D S.aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a) := by
  have h_step_2799 := alg_hom_of_derivation_lem_26 D a z hz ha i
  have hb := h_step_2799.ne
  have hp := h_step_2799.aux_sym_8187 0 1 (by decide)
  have h0 := ne_zero_of_valuation_derivation_lem_37 D S.aux_sym_6643 S.aux_sym_6643 _ (fun _ => rfl) hb hp
  have aux_sym_1338 := eq_zero_of_valuation_derivation_lem_25 D S.aux_sym_6643 _ S.aux_sym_4058 hb hp
  refine ⟨h_step_2799, h0.1, aux_sym_1338, fun d hd => ?_⟩
  obtain ⟨hn1, hn2, hl⟩ := ne_zero_of_valuation_derivation_lem_37 D (S.w d) S.aux_sym_6643 _ (S.size d) hb hp
  exact (aux_sym_10694 hn1 hn2).2 (Or.inr ⟨hl, by rw [aux_sym_1338]; exact hd⟩)

end aux_sym_9452

theorem aux_sym_9452 : auxDef_9979 := by
  intro hC hT hF hN h_step_45233 hE hO h_step_33499 h_step_3933 hSp K F _ _ _ _ _ D a z B C hz ha hm hb h_step_20283
  obtain ⟨⟨aux_sym_8863, h_step_8686⟩, X, ⟨x0, h_step_473⟩, aux_sym_3246⟩ := hE K F D a z B C hz ha hm hb h_step_20283
  have hX : X ≠ 0 := h_step_473.1.1
  have h_step_51372 : aux_sym_9748 X = 0 := h_step_473.1.2.1
  have step : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
      aux_sym_5675 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Top (C.S x') a (algebraMap K F z) X :=
    fun x d x' d' he h => aux_sym_3246 x' (aux_sym_9452.alg_hom_eq_of_derivation_complex_lem hT h_step_45233 K F D a z B C hz ha X hX h_step_51372 x x' d d' he h)
  refine ⟨X, hX, ?_⟩
  rcases aux_sym_9452.aux_sym_3074 hC K F D (C.S x0) a z X hz ha h_step_473 with hout | ⟨i, h_step_10207⟩
  · left
    have h_step_50504 : ∀ x, AuxStruct21 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z) X ∧ Top (C.S x) a (algebraMap K F z) X := by
      refine aux_sym_9452.of_derivation_complex_lem_2 C _ ?_ x0 ⟨hout, h_step_473⟩
      rintro x d x' d' he ⟨h_step_12583, htx⟩
      have aux_sym_1338 := hO K F D (C.S x) a z X hz ha htx h_step_12583 d
      have ht' := step x d x' d' he aux_sym_1338.2.1
      refine ⟨⟨?_, ht'.2.1, ht'.2.2.1⟩, ht'⟩
      rintro ⟨q, hq⟩
      obtain ⟨s, hs⟩ := ((hT K F D (C.S x') a z X hz ha).2 d').2.2 q.1 ⟨q.2, hq⟩
      exact aux_sym_1338.1 ⟨(q.1, s), (aux_sym_9452.alg_hom_iff_of_derivation_complex_lem h_step_45233 K F D a z B C hz ha x x' d d' he (q.1, s)).2 hs⟩
    intro x d
    exact hO K F D (C.S x) a z X hz ha (h_step_50504 x).2 (h_step_50504 x).1 d
  · by_cases h_step_27684 : aux_sym_142 D (C.S x0).aux_sym_6643 (C.S x0).δ0 (aux_sym_425 (algebraMap K F z) i a) X
    · right
      have aux_sym_10493 : ∀ x, Flat (C.S x) (aux_sym_425 (algebraMap K F z) i a) X := by
        refine aux_sym_9452.of_derivation_complex_lem_2 C _ ?_ x0 (h_step_33499 K F D (C.S x0) a z X hz ha h_step_473 i h_step_27684)
        intro x d x' d' he hfx
        have hfd := hfx.2.2.2 d
        have ht' := step x d x' d' he (aux_sym_9452.alg_hom_eq_of_derivation_lem_35 hC K F D (C.S x) a z X hz ha i d hfd.1)
        have h_step_35511 := aux_sym_9452.alg_hom_of_derivation_complex_lem hC h_step_45233 K F D a z B C hz ha X x x' d d' he ht' i hfd
        obtain ⟨s, hs, -, -⟩ := h_step_35511.1
        have hz' := aux_sym_9452.alg_hom_of_derivation_lem_16 hC hT hO K F D (C.S x') a z X hz ha ht' i s d' hs
        have h_step_9317 : aux_sym_142 D (C.S x').aux_sym_6643 (C.S x').δ0 (aux_sym_425 (algebraMap K F z) i a) X := by
          by_contra hn
          exact (h_step_3933 K F D (C.S x') a z X hz ha ht' i hz' hn).2.1 d' h_step_35511
        exact h_step_33499 K F D (C.S x') a z X hz ha ht' i h_step_9317
      have := C.finite
      have : Nonempty C.V := ⟨x0⟩
      obtain ⟨x1, hx1⟩ := Finite.exists_max fun x => aux_sym_6360 (auxDef_189 D (C.S x).aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a))
      generalize hL : auxDef_189 D (C.S x1).aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a) = L at hx1
      have hmax : ∀ x, auxDef_189 D (C.S x).aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a) = L → auxDef_11277 (C.S x) (aux_sym_425 (algebraMap K F z) i a) L := by
        intro x hx
        obtain ⟨h_step_42286, -, -, hle⟩ := aux_sym_9452.alg_hom_ne_zero_of_derivation_lem K F D (C.S x) a z hz ha i
        have hst := hSp K F D (C.S x) (aux_sym_425 (algebraMap K F z) i a) z X hz h_step_42286 (aux_sym_10493 x) (fun d => hle d (by
          rcases C.kinds x d with ⟨⟨x', d'⟩, he⟩ | hk | hk
          · obtain ⟨len, hlen, hI⟩ := aux_sym_9452.alg_hom_lt_of_derivation_complex_lem_2 h_step_45233 K F D a z B C hz ha x x' d d' he
            exact aux_sym_9452.aux_le_lem_6271 hlen (hI i).2 (hx1 x') (by rw [hx])
          · exact (aux_sym_9452.alg_hom_le_of_derivation_lem_6 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).2
          · exact (aux_sym_9452.alg_hom_le_of_derivation_lem_6 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).2))
        rw [hx] at hst
        exact hst
      have hM : ∀ x, auxDef_189 D (C.S x).aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a) = L := by
        refine aux_sym_9452.of_derivation_complex_lem_2 C _ ?_ x1 hL
        intro x d x' d' he hx
        have hst := hmax x hx
        obtain ⟨-, aux_sym_8036, aux_sym_1338, -⟩ := aux_sym_9452.alg_hom_ne_zero_of_derivation_lem K F D (C.S x) a z hz ha i
        obtain ⟨-, hne', h_step_15650, -⟩ := aux_sym_9452.alg_hom_ne_zero_of_derivation_lem K F D (C.S x') a z hz ha i
        obtain ⟨len, -, hI⟩ := aux_sym_9452.alg_hom_lt_of_derivation_complex_lem_2 h_step_45233 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).2
        have h2 : aux_sym_9748 (auxDef_189 D ((C.S x).w d) (aux_sym_425 (algebraMap K F z) i a)) = 0 := by
          rw [hst.2.1 d, ← hx]; exact aux_sym_1338
        rw [h2] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [← hx]
        exact aux_sym_9452.aux_eq_lem_13371 hne' aux_sym_8036 h1 (by rw [h_step_15650, aux_sym_1338])
      exact ⟨i, L, fun x => ⟨aux_sym_10493 x, hmax x (hM x)⟩⟩
    · exfalso
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : C.V → ℝ, ∀ x,
          Φ x = aux_sym_6360 (aux_sym_43 (C.S x).aux_sym_6643 (aux_sym_425 (algebraMap K F z) i a) * aux_sym_2 D (C.S x).aux_sym_6643 a) := ⟨_, fun _ => rfl⟩
      obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : C.V → Prop, ∀ x, Z x ↔ (Top (C.S x) a (algebraMap K F z) X ∧
          auxDef_71 D (C.S x).aux_sym_6643 (C.S x).δ0 (aux_sym_425 (algebraMap K F z) i a) X ∧
          ¬ aux_sym_142 D (C.S x).aux_sym_6643 (C.S x).δ0 (aux_sym_425 (algebraMap K F z) i a) X) := ⟨_, fun _ => Iff.rfl⟩
      have hnext : ∀ x d x' d', Z x → C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
          aux_sym_5675 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Z x' := by
        intro x d x' d' hx he hxi
        rw [aux_sym_5944] at hx
        have ht' := step x d x' d' he hxi
        obtain ⟨s, hs, -, -⟩ := hx.2.1
        obtain ⟨s', hs'⟩ := ((hT K F D (C.S x) a z X hz ha).2 d).2.2 i ⟨s, hs⟩
        have hr' := (aux_sym_9452.alg_hom_iff_of_derivation_complex_lem h_step_45233 K F D a z B C hz ha x x' d d' he (i, s')).1 hs'
        rw [aux_sym_5944]
        refine ⟨ht', aux_sym_9452.alg_hom_of_derivation_lem_16 hC hT hO K F D (C.S x') a z X hz ha ht' i s' d' hr', ?_⟩
        intro hf
        have hfl := h_step_33499 K F D (C.S x') a z X hz ha ht' i hf
        have h_step_14939 := aux_sym_9452.alg_hom_of_derivation_complex_lem hC h_step_45233 K F D a z B C hz ha X x' x d' d (C.symm _ _ he) hx.1 i
          (hfl.2.2.2 d')
        exact (h_step_3933 K F D (C.S x) a z X hz ha hx.1 i hx.2.1 hx.2.2).2.1 d h_step_14939
      have := C.finite
      obtain ⟨x1, h_step_38843, hx1⟩ := Set.exists_max_image {x | Z x} Φ (Set.toFinite _)
        ⟨x0, (aux_sym_5944 x0).2 ⟨h_step_473, h_step_10207, h_step_27684⟩⟩
      have hM : ∀ x, Z x ∧ Φ x = Φ x1 := by
        refine aux_sym_9452.of_derivation_complex_lem_2 C _ ?_ x1 ⟨h_step_38843, rfl⟩
        rintro x d x' d' he ⟨hx, h_step_34320⟩
        have hx' := (aux_sym_5944 x).1 hx
        have h_step_30039 := h_step_3933 K F D (C.S x) a z X hz ha hx'.1 i hx'.2.1 hx'.2.2
        have hdir : ∀ d, aux_sym_5675 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 →
            0 ≤ aux_sym_9748 (aux_sym_43 ((C.S x).w d) (aux_sym_425 (algebraMap K F z) i a) * aux_sym_2 D ((C.S x).w d) a) := by
          intro d hd
          rcases C.kinds x d with ⟨⟨x'', d''⟩, aux_sym_7719⟩ | hk | hk
          · have h_step_32611 := hnext x d x'' d'' hx aux_sym_7719 hd
            obtain ⟨len, hlen, hI⟩ := aux_sym_9452.alg_hom_lt_of_derivation_complex_lem_2 h_step_45233 K F D a z B C hz ha x x'' d d'' aux_sym_7719
            have h2 := hx1 x'' h_step_32611
            rw [hΦ, hΦ] at h2
            rw [hΦ, hΦ] at h_step_34320
            exact aux_sym_9452.aux_le_lem_6271 hlen (hI i).1 h2 h_step_34320
          · exact (aux_sym_9452.alg_hom_le_of_derivation_lem_6 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).1
          · exact (aux_sym_9452.alg_hom_le_of_derivation_lem_6 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).1
        obtain ⟨hxi, h_step_28449⟩ := h_step_30039.2.2 hdir d
        refine ⟨hnext x d x' d' hx he hxi, ?_⟩
        obtain ⟨len, -, hI⟩ := aux_sym_9452.alg_hom_lt_of_derivation_complex_lem_2 h_step_45233 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).1
        rw [h_step_28449] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [hΦ x', h1, ← hΦ x]
        exact h_step_34320
      have hxm := (aux_sym_5944 aux_sym_8863).1 (hM aux_sym_8863).1
      exact (h_step_3933 K F D (C.S aux_sym_8863) a z X hz ha hxm.1 i hxm.2.1 hxm.2.2).1 h_step_8686

end aux_sym_5167.aux_sym_4461
