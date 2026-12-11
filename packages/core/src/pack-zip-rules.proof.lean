import «pack-zip-rules.def»
import «pack-zip-rules.spec»

set_option velvet.semantics.termination "total"

open PackZipRules

prove_correct knownPlatform by
  velvet_vcgen [knownPlatform] with finish [Pure.knownPlatform]

prove_correct linksKept by
  velvet_vcgen [linksKept] with finish [Pure.linksKept]

prove_correct entryKind by
  velvet_vcgen [entryKind] with finish [Pure.entryKind]

prove_correct lacksFrom by
  velvet_vcgen [lacksFrom] with finish

prove_correct nameKept by
  velvet_vcgen [nameKept]
  all_goals (simp only [Pure.nameKept, lacks_iff]; try grind)

prove_correct entryMode by
  velvet_vcgen [entryMode] with finish [Pure.entryMode]

prove_correct externalAttributes by
  velvet_vcgen [externalAttributes] with finish [Pure.externalAttributes]

prove_correct bytesBefore by
  velvet_vcgen [bytesBefore] with finish

prove_correct entryBefore by
  velvet_vcgen [entryBefore] with finish [Pure.entryBefore]

prove_correct nameFlags by
  velvet_vcgen [nameFlags] with finish

prove_correct isAsciiLetter by
  velvet_vcgen [isAsciiLetter] with finish

prove_correct staysInside by
  velvet_vcgen [staysInside] with finish

prove_correct relativeTarget by
  velvet_vcgen [relativeTarget]
  all_goals (simp only [relative_target_iff]; try grind)

prove_correct linkKept by
  velvet_vcgen [linkKept]
  all_goals (simp only [link_kept_iff]; try grind)

prove_correct keepsCompressed by
  velvet_vcgen [keepsCompressed] with finish [Pure.keepsCompressed]

prove_correct entryZip64 by
  velvet_vcgen [entryZip64] with finish [Pure.entryZip64]

prove_correct directoryRecord by
  velvet_vcgen [directoryRecord] with finish [Pure.directoryRecord]

prove_correct readBack by
  velvet_vcgen [readBack] with (expose_names; try finish)
  all_goals (have := read_back size compressed offset; grind)

prove_correct zip64End by
  velvet_vcgen [zip64End] with finish [Pure.zip64End]

prove_correct versionNeeded by
  velvet_vcgen [versionNeeded] with finish [Pure.versionNeeded]

prove_correct spotAnyIsPlatform by
  velvet_vcgen [spotAnyIsPlatform] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotAnyIsPlatform, Pure.knownPlatform]; decide)

prove_correct spotBarePlatformRefused by
  velvet_vcgen [spotBarePlatformRefused] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotBarePlatformRefused, Pure.knownPlatform]; decide)

prove_correct spotLinuxKeepsLinks by
  velvet_vcgen [spotLinuxKeepsLinks] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinuxKeepsLinks, Pure.linksKept]; decide)

prove_correct spotDarwinKeepsLinks by
  velvet_vcgen [spotDarwinKeepsLinks] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotDarwinKeepsLinks, Pure.linksKept]; decide)

prove_correct spotWindowsRefusesLinks by
  velvet_vcgen [spotWindowsRefusesLinks] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotWindowsRefusesLinks, Pure.linksKept]; decide)

prove_correct spotAnyRefusesLinks by
  velvet_vcgen [spotAnyRefusesLinks] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotAnyRefusesLinks, Pure.linksKept]; decide)

prove_correct spotOtherKindRefused by
  velvet_vcgen [spotOtherKindRefused] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotOtherKindRefused, Pure.entryKind]; decide)

prove_correct spotLinkKind by
  velvet_vcgen [spotLinkKind] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkKind, Pure.entryKind]; decide)

prove_correct spotBackslashNameRefused by
  velvet_vcgen [spotBackslashNameRefused] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotBackslashNameRefused, Pure.nameKept,
    
    lacks_hit, lacks_next])

prove_correct spotDotsNameKept by
  velvet_vcgen [spotDotsNameKept] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotDotsNameKept, Pure.nameKept,
    
    lacks_end, lacks_next])

prove_correct spotFolderMode by
  velvet_vcgen [spotFolderMode] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotFolderMode, Pure.entryMode]; decide)

prove_correct spotExecutableFileMode by
  velvet_vcgen [spotExecutableFileMode] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotExecutableFileMode, Pure.entryMode]; decide)

prove_correct spotPlainFileMode by
  velvet_vcgen [spotPlainFileMode] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotPlainFileMode, Pure.entryMode]; decide)

prove_correct spotLinkMode by
  velvet_vcgen [spotLinkMode] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkMode, Pure.entryMode]; decide)

prove_correct spotFolderAttributes by
  velvet_vcgen [spotFolderAttributes] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotFolderAttributes,
    Pure.externalAttributes]; decide)

prove_correct spotFileBeforeLink by
  velvet_vcgen [spotFileBeforeLink] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotFileBeforeLink,
    Pure.entryBefore,
    before_differ]; decide)

prove_correct spotBytewiseOrder by
  velvet_vcgen [spotBytewiseOrder] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotBytewiseOrder,
    Pure.entryBefore,
    before_differ]; decide)

prove_correct spotPrefixFirst by
  velvet_vcgen [spotPrefixFirst] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotPrefixFirst,
    Pure.entryBefore,
    before_short, before_same]; decide)

prove_correct spotUtf8Order by
  velvet_vcgen [spotUtf8Order] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotUtf8Order,
    Pure.entryBefore,
    before_differ]; decide)

prove_correct spotSameNameNotBefore by
  velvet_vcgen [spotSameNameNotBefore] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotSameNameNotBefore,
    Pure.entryBefore,
    before_end, before_same]; decide)

prove_correct spotAsciiNameFlags by
  velvet_vcgen [spotAsciiNameFlags] with (expose_names; try finish)
  all_goals (exact ensures_2.mpr (by decide))

prove_correct spotDelIsAscii by
  velvet_vcgen [spotDelIsAscii] with (expose_names; try finish)

prove_correct spotByte128NotAscii by
  velvet_vcgen [spotByte128NotAscii] with (expose_names; try finish)
  all_goals (rcases ensures_1 with h | h
             · exact absurd (ensures_2.mp h) (by decide)
             · exact h)

prove_correct spotUtf8NameFlags by
  velvet_vcgen [spotUtf8NameFlags] with (expose_names; try finish)
  all_goals (rcases ensures_1 with h | h
             · exact absurd (ensures_2.mp h) (by decide)
             · exact h)

prove_correct spotLinkAttributes by
  velvet_vcgen [spotLinkAttributes] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkAttributes, Pure.externalAttributes]; decide)

prove_correct spotClimbingTargetRelative by
  velvet_vcgen [spotClimbingTargetRelative] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotClimbingTargetRelative, Pure.relativeTarget, Pure.isAsciiLetter, lacks_end, lacks_next]; decide)

prove_correct spotDriveTargetNotRelative by
  velvet_vcgen [spotDriveTargetNotRelative] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotDriveTargetNotRelative, Pure.relativeTarget, Pure.isAsciiLetter, lacks_end, lacks_next]; decide)

prove_correct spotLinkInside by
  velvet_vcgen [spotLinkInside] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkInside,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, lacks_next, stays_end, stays_down, stays_char]; decide)

prove_correct spotLinkUpAndIn by
  velvet_vcgen [spotLinkUpAndIn] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkUpAndIn,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, lacks_next, stays_end, stays_up, stays_down, stays_char]; decide)

prove_correct spotLinkToRoot by
  velvet_vcgen [spotLinkToRoot] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkToRoot,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, lacks_next, stays_end, stays_char]; decide)

prove_correct spotLinkLeavesRoot by
  velvet_vcgen [spotLinkLeavesRoot] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkLeavesRoot,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, lacks_next, stays_end, stays_up, stays_char]; decide)

prove_correct spotLinkLeavesAndReturns by
  velvet_vcgen [spotLinkLeavesAndReturns] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkLeavesAndReturns,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, lacks_next, stays_end, stays_up, stays_down, stays_char]; decide)

prove_correct spotLinkDotsName by
  velvet_vcgen [spotLinkDotsName] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkDotsName,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, lacks_next, stays_end, stays_char]; decide)

prove_correct spotLinkDotParts by
  velvet_vcgen [spotLinkDotParts] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkDotParts,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, lacks_next, stays_end, stays_skip, stays_down, stays_char]; decide)

prove_correct spotLinkAbsoluteRefused by
  velvet_vcgen [spotLinkAbsoluteRefused] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkAbsoluteRefused,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, lacks_next, stays_end, stays_skip, stays_down, stays_char]; decide)

prove_correct spotLinkBackslashRefused by
  velvet_vcgen [spotLinkBackslashRefused] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkBackslashRefused,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_hit, lacks_next, stays_end, stays_char]; decide)

prove_correct spotLinkDriveRefused by
  velvet_vcgen [spotLinkDriveRefused] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkDriveRefused,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, lacks_next, stays_end, stays_char]; decide)

prove_correct spotLinkEmptyRefused by
  velvet_vcgen [spotLinkEmptyRefused] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotLinkEmptyRefused,
    Pure.linkKept, Pure.isAsciiLetter,
    lacks_end, stays_end]; decide)

prove_correct spotStoredWhenNotSmaller by
  velvet_vcgen [spotStoredWhenNotSmaller] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotStoredWhenNotSmaller,
    Pure.keepsCompressed]; decide)

prove_correct spotZip64AtThreshold by
  velvet_vcgen [spotZip64AtThreshold] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotZip64AtThreshold,
    Pure.entryZip64]; decide)

prove_correct spotNoZip64Below by
  velvet_vcgen [spotNoZip64Below] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotNoZip64Below,
    Pure.entryZip64]; decide)

prove_correct spotRecordSmall by
  velvet_vcgen [spotRecordSmall] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotRecordSmall,
    
    Pure.directoryRecord]; decide)

prove_correct spotRecordBigFile by
  velvet_vcgen [spotRecordBigFile] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotRecordBigFile,
    
    Pure.directoryRecord]; decide)

prove_correct spotRecordBigOffset by
  velvet_vcgen [spotRecordBigOffset] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotRecordBigOffset,
    
    Pure.directoryRecord]; decide)

prove_correct spotZip64EndAtEntries by
  velvet_vcgen [spotZip64EndAtEntries] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotZip64EndAtEntries,
    
    Pure.zip64End]; decide)

prove_correct spotNoZip64EndBelow by
  velvet_vcgen [spotNoZip64EndBelow] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotNoZip64EndBelow,
    
    Pure.zip64End]; decide)

prove_correct spotZstdVersion by
  velvet_vcgen [spotZstdVersion] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotZstdVersion,
    
    Pure.versionNeeded]; decide)

prove_correct spotZip64Version by
  velvet_vcgen [spotZip64Version] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotZip64Version,
    
    Pure.versionNeeded]; decide)

prove_correct spotPlainVersion by
  velvet_vcgen [spotPlainVersion] with (expose_names; try finish)
  all_goals (simp (disch := decide) only [Pure.spotPlainVersion,
    
    Pure.versionNeeded]; decide)
