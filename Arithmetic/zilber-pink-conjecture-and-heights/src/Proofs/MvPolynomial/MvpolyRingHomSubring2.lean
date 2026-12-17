import Proofs.MvPolynomial.MvpolyPolyRingHom81

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.aux_sym_3900
open aux_sym_9078.aux_sym_3096 aux_sym_6671.N
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {n : ℕ}

def aux_sym_87 (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (c : ℕ) (ψ : K) : Prop :=
  ∀ O ∈ 𝒪, O.valuation (j ψ) = O.valuation z ^ c
structure AuxStruct232 (j : K →+* L) (𝒪 : Set (ValuationSubring L)) (z : L) (A N : ℕ) (a : K → ℕ) (t : Fin n → K) (Ψ : Finset K) : Prop where
  aux_sym_7014 : ∀ O ∈ 𝒪, O.valuation z ≤ 1
  aux_sym_10678 : ∀ O ∈ 𝒪, (N : L)⁻¹ ∈ O
  t1 : ∀ O ∈ 𝒪, ∀ i, O.valuation (j (t i)) ≤ O.valuation z ^ a (t i)
  le : ∀ ψ ∈ Ψ, a ψ ≤ A
  u1 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation (j ψ) ≤ O.valuation z ^ a ψ) → aux_sym_87 j 𝒪 z (a ψ) ψ
  aux_sym_8753 : ∀ ψ ∈ Ψ, ∀ c, aux_sym_87 j 𝒪 z c ψ → aux_sym_87 j 𝒪 z (a ψ) ψ
  aux_sym_10939 : ∀ ψ ∈ Ψ, ∀ ψ' ∈ Ψ, ψ - ψ' ∈ Ψ → a ψ ≤ a ψ' → a ψ ≤ a (ψ - ψ')
  u4 : ∀ ψ ∈ Ψ, (∀ O ∈ 𝒪, O.valuation z = 1 → ∀ g ∈ aux_sym_4592 O, (∀ i, g (j (t i)) = j (t i)) → g (j ψ) = j ψ) →
    (∀ O ∈ 𝒪, O.valuation z ^ A ≤ O.valuation (j ψ)) → aux_sym_87 j 𝒪 z (a ψ) ψ
def AuxNs4126 (x t : Fin n → K) (Ψ h_step_17131 B : Finset K) : Prop := ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L),
  (∀ i, ι (j (t i)) = j (t i)) → ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∧ ∀ i, ι (j (x i)) = j (x i)) ∨
    ∃ ψ ∈ Ψ, ∃ ψ' ∈ h_step_17131, ∃ b ∈ B, (ι (j ψ) - j ψ) * j b = j ψ'
structure aux_sym_6157 (x : Fin n → K) (Ψ B : Finset K) (N : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop where
  mem : ∀ i, t i ∈ Ψ
  int : ∀ O : ValuationSubring K, (∀ i, t i ∈ O) → (N : K)⁻¹ ∈ O → ∀ i, x i ∈ O
  aux_sym_9828 : AuxNs4126 x t Ψ Ψ B
  ord : ∀ (L : Type) [Field L] [CharZero L] (j : K →+* L) 𝒪 z A, AuxStruct232 j 𝒪 z A N a t Ψ → ∀ ψ ∈ Ψ, aux_sym_87 j 𝒪 z (a ψ) ψ
def aux_sym_5412 (x : Fin n → K) (Φ : Finset K) : Prop := ∃ (Ψ B : Finset K) (N : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ aux_decl_700 x) ∧
  (∀ b ∈ B, b ∈ aux_decl_700 x) ∧ ∀ a, ∃ t, aux_sym_6157 x Ψ B N a t

variable {j : K →+* L} {𝒪 : Set (ValuationSubring L)} {z : L} {A N : ℕ} {a : K → ℕ} {t x : Fin n → K} {Ψ Φ B : Finset K}

omit [CharZero K] in
theorem AuxStruct232.mono (c : AuxStruct232 j 𝒪 z A N a t Ψ) {m N' : ℕ} {t' : Fin m → K} (aux_sym_3759 : 0 < N) (d : N' ∣ N) (h : ∀ i, ∃ k, t' i = t k)
    (s : Φ ⊆ Ψ) : AuxStruct232 j 𝒪 z A N' a t' Φ :=
  ⟨c.aux_sym_7014, fun O o => aux_mem_lem_1643 (c.aux_sym_10678 O o) aux_sym_3759 d, fun O o i => (h i).elim fun k e => e ▸ c.t1 O o k, fun ψ m => c.le ψ (s m),
    fun ψ m => c.u1 ψ (s m), fun ψ m => c.aux_sym_8753 ψ (s m), fun ψ m ψ' m' k => c.aux_sym_10939 ψ (s m) ψ' (s m') (s k),
    fun ψ m u => c.u4 ψ (s m) fun O o e g i f => u O o e g i fun k => (h k).elim fun l e => e ▸ f l⟩

variable [IsAlgClosed K]

omit [CharZero K] in
theorem aux_sym_2577 (H : ∀ F, F ≠ 0 → aux_sym_5412 x {aux_sym_1037 x F}) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ aux_decl_700 x) : aux_sym_5412 x Φ := by
  classical
  choose! s s1 s2 using fun φ (h : φ ∈ Φ) => conj (hΦ φ h).2
  obtain ⟨F, aux_sym_849, hF⟩ := ne_zero_of_finset_lem_11 (x := x) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact sub_mem (s1 φ m r h') (hΦ φ m).2
  obtain ⟨Ψ, B, N, sub, aux_sym_3759, hΨ, hB, H⟩ := H F aux_sym_849
  have mF := sub (Finset.mem_singleton_self _)
  have h1 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ ψ ∈ aux_decl_700 x := fun ψ h => (Finset.mem_union.1 h).elim (hΨ ψ) (hΦ ψ)
  have h2 : ∀ b ∈ B ∪ Finset.image (aux_sym_1037 x F / ·) _, b ∈ aux_decl_700 x := fun b h =>
    (Finset.mem_union.1 h).elim (hB b) fun h => Finset.forall_mem_image.2 (fun d => hF d) b h
  refine ⟨_, _, N, Finset.subset_union_right, aux_sym_3759, h1, h2, fun a => (H a).imp fun t aux_sym_8248 => ?_⟩
  have sp : AuxNs4126 x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (aux_sym_1037 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, aux_sym_9404, e⟩ := aux_sym_8248.aux_sym_9828 L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ aux_sym_9404, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (aux_sym_8248.mem i), aux_sym_8248.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := aux_sym_8248.ord L j 𝒪 z A (c.mono aux_sym_3759 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ aux_decl_700 x, j b ∈ O := fun O o b hb => aux_iff_lem_131.1 hb (O.comap j) (aux_sym_8248.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.aux_sym_7014 O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.aux_sym_10678 O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o aux_sym_7014 g aux_sym_6690 fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (aux_lt_lem_969 (aux_lem_474 (az O o b (h2 b hb))) (aux_sym_6690 _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, aux_sym_7014, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.aux_sym_7014 O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (aux_sym_1037 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (aux_lem_474 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

omit [IsAlgClosed K] in
theorem aux_sym_10407 (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (aux_sym_849 : F ≠ 0) : aux_sym_5412 x {aux_sym_1037 x F} := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 aux_sym_849
  rw [eq_intCast, map_intCast]
  refine ⟨_, ∅, _, subset_rfl, Int.natAbs_pos.2 c0, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    intCast_mem _ c⟩, by simp, fun a => ⟨x, (·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.aux_sym_8753 ψ h 0 fun O o => ?_⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact aux_lem_7563 (k.aux_sym_10678 O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

omit [CharZero K] [IsAlgClosed K] [CharZero L] in
theorem prod_lem_5 (S : Multiset K) (h : ∀ q ∈ S, aux_sym_87 j 𝒪 z (a q) q) : aux_sym_87 j 𝒪 z (S.map a).sum S.prod := fun O o => by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons q S ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, map_mul, map_mul, pow_add,
      h q (Multiset.mem_cons_self _ _) O o, ih fun q m => h q (Multiset.mem_cons_of_mem m)]
omit [CharZero K] [IsAlgClosed K] [Field K] in
theorem aux_lem_7911 (p : K) (t : Fin n → K) : ∃ T : Fin (n + 1) → K, T ∘ Fin.succ = t ∧
    ∀ q : K → Prop, (∀ i, q (T i)) ↔ q p ∧ ∀ i, q (t i) := ⟨Fin.cons p t, rfl, fun _ => Fin.forall_fin_succ⟩
omit [CharZero K] [IsAlgClosed K] in
theorem aux_lem_326 {S : Subring K} {p q : K} (h : p - q ∈ S) : p ∈ S ↔ q ∈ S :=
  ⟨fun m => sub_sub_cancel p q ▸ sub_mem m h, fun m => sub_add_cancel p q ▸ add_mem h m⟩

theorem aux_sym_8847 (sh : mvpolyPolyCoeffDef_3) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ aux_decl_700 x) → aux_sym_5412 x Φ)
    {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) (F : MvPolynomial (Fin (n + 1)) ℤ) (aux_sym_849 : F ≠ 0) : aux_sym_5412 x {aux_sym_1037 x F} := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, aux_sym_3759, a1, a2, a3, hP, hA, hS, d1, d2, e⟩ := aux_decl_135 sh hx aux_sym_849
  have az : ∀ b ∈ aux_decl_700 x', b ∈ aux_decl_700 x := fun b h => aux_iff_lem_131.2 fun O o => aux_iff_lem_131.1 h O fun i => aux_iff_lem_131.1 (a1 i) O o
  have aux_sym_7635 : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := aux_lem_7911 y x'
    obtain ⟨b, c⟩ := (h (· ∈ aux_sym_4464 T)).1 (aux_sym_1568 T)
    exact (aux_lem_26436 hx (hA (aux_sym_4464 T) c b (by simpa using aux_mem_lem_207 T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', sub, h_step_1023, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) aux_sym_7635
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact sub_mem (hP p m).2 (hP q m').2⟩
  have aux_sym_3724 : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, cs⟩ : ∃ Ω : Finset K, ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (aux_sym_1037 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (aux_sym_1037 x F) (P ∪ Ψ), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have aux_sym_8611 := mul_pos aux_sym_3759 h_step_1023
  refine ⟨Ω, B, _, Finset.singleton_subset_iff.2 s0, aux_sym_8611, (cs _).2 ⟨⟨(aux_lem_1971 hx).aux_sym_82 aux_sym_849, aux_sym_8037 _ (aux_mem_lem_689 x) F⟩,
    fun p m => (hP p m).imp_right fun h => (aux_lem_326 (az _ h)).2 a2, fun ψ m => (hΨ ψ m).imp_right (az ψ)⟩,
    fun b h => az b (hB b h), fun a => ?_⟩
  obtain ⟨t, aux_sym_8248⟩ := H a
  obtain ⟨p, mp, aux_sym_4537⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := aux_lem_7911 p t
  refine ⟨T, (hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (aux_sym_8248.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := aux_sym_8248.int O o' (aux_mem_lem_1643 h aux_sym_8611 (dvd_mul_left _ _))
    exact hA O.toSubring this ((aux_lem_326 (S := O.toSubring) (aux_iff_lem_131.1 (hP p mp).2 O this)).1 o)
      (aux_mem_lem_1643 (A := O) h aux_sym_8611 (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (aux_sym_8248.aux_sym_9828 L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have aux_sym_2616 : ∀ q ∈ P, ι (j q) = j q := fun q m => (aux_sym_3724 q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (aux_lem_326 (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have aux_sym_9157 := hA (((ι : L →+* L).comp j).eqLocus j) f2 (aux_sym_2616 y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aux_sym_8037 _ aux_sym_9157 F, aux_sym_2616, f1⟩, aux_sym_9157⟩
  have M := aux_sym_8248.ord L j 𝒪 z A (c.mono aux_sym_8611 (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have h_step_37566 : ∀ q ∈ P, aux_sym_87 j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.aux_sym_7014 O o) (aux_sym_4537 q m))
    obtain e | d := aux_sym_3724 q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.aux_sym_7014 O o)
      (c.aux_sym_10939 q (s1 q m) p (s1 p mp) (s2 _ d) (aux_sym_4537 q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => aux_sym_87 j 𝒪 z (a ψ) ψ).2 ⟨c.aux_sym_8753 _ s0 (S.map a).sum fun O o => ?_, h_step_37566, M⟩
  have h := aux_mem_lem_1643 (c.aux_sym_10678 O o) aux_sym_8611 (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, aux_lem_7563 h aux_sym_3759 d1, aux_lem_7563 h aux_sym_3759 d2, one_pow, one_mul] at this
  exact this.trans (prod_lem_5 S (fun q m => h_step_37566 q (hS q m)) O o)

theorem aux_sym_1403 (sh : mvpolyPolyCoeffDef_3) (n : ℕ) : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ aux_decl_700 x) → aux_sym_5412 x Φ := by
  induction n with
  | zero => exact fun x _ _ => aux_sym_2577 (aux_sym_10407 x)
  | succ n ih => exact fun _ _ h => aux_sym_2577 (aux_sym_8847 sh ih h)

end aux_sym_6671.H.aux_sym_3900
