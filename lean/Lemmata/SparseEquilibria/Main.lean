module

public import Lemmata.SparseEquilibria.ColumnFormats
public import Lemmata.SparseEquilibria.FullExchange
public import Lemmata.SparseEquilibria.PaperTM

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.SparseEquilibria.Exchange

open Lemmata.PolyhedralPPAD
open Asm SparseVI Superstring.BitCode Superstring.BitCode.Poly Complexity

variable {t : ℕ}

-- DOCS_BEGIN_MAIN
/-- The four formats, common marginal decoder and polynomially short membership
answers all refer to the same exponent of the encoded game length. -/
theorem sparse_column_complete (ht : 0 < t) :
    ∃ c : ℕ, 0 < c ∧ ColumnFormats c t ∧ ShortAnswers c t ∧
      FiniteTM (instanceBytes c) ∧ FiniteTM (readW c) ∧
      FiniteTM (readU t c) ∧ FiniteTM (readT c) ∧ AllFormats c t := by
  obtain ⟨c, hc, h⟩ := column_formats ht
  obtain ⟨b, w, u, r, hm⟩ := sparse_membership c t ht
  exact ⟨c, hc, h, short_answers c ht, b.finiteTM, w.finiteTM,
    u.finiteTM, r.finiteTM, hm⟩
-- DOCS_END_MAIN

end Lemmata.SparseEquilibria.Exchange
